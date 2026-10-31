use yansi::Paint;

use crate::context::SmtSolver;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout};
use std::sync::mpsc::{Receiver, Sender, channel};

struct SolverInfo {
    executable_name: &'static str,
    env_path_var: &'static str,
}

impl SolverInfo {
    pub fn new(solver: &SmtSolver) -> Self {
        match solver {
            SmtSolver::Z3 => SolverInfo { executable_name: "z3", env_path_var: "VERUS_Z3_PATH" },
            SmtSolver::Cvc5 => {
                SolverInfo { executable_name: "cvc5", env_path_var: "VERUS_CVC5_PATH" }
            }
            SmtSolver::OxiZ => {
                // `oxiz` is the binary name shipped by oxiz-cli's
                // `[[bin]]` table (Honey-Be/oxiz fork, branch
                // `0.2.3-feat/writer`).
                SolverInfo { executable_name: "oxiz", env_path_var: "VERUS_OXIZ_PATH" }
            }
            SmtSolver::Adsmt => {
                // `lu-smt` is the binary name shipped by adsmt-cli's
                // `[[bin]]` table (newsniper-org/adsmt, testing channel
                // per Y4 unified-toolkit-pin §10.6).
                SolverInfo { executable_name: "lu-smt", env_path_var: "VERUS_ADSMT_PATH" }
            }
        }
    }

    pub fn executable(&self) -> String {
        if let Ok(path) = std::env::var(self.env_path_var) {
            path
        } else if cfg!(windows) {
            self.executable_name.to_string() + ".exe"
        } else {
            self.executable_name.to_string()
        }
    }
}

pub struct SmtProcess {
    requests: Option<Sender<Vec<u8>>>,
    responses_buf_recv:
        Option<(BufReader<ChildStdout>, Receiver<(BufReader<ChildStdout>, Vec<String>)>)>,
    recv_requests: Sender<BufReader<ChildStdout>>,
    child: Child,
    transcript_log: Option<Box<dyn std::io::Write>>,
}

const DONE: &str = "<<DONE>>";
const DONE_QUOTED: &str = "\"<<DONE>>\"";

/// A separate thread writes data to the SMT solver over a pipe.
/// (Rust's documentation says you need a separate thread; otherwise, it lets the pipes deadlock.)
pub(crate) fn writer_thread(requests: Receiver<Vec<u8>>, mut smt_pipe_stdin: ChildStdin) {
    while let Ok(req) = requests.recv() {
        smt_pipe_stdin
            .write_all(&req)
            .and_then(|_| writeln!(&smt_pipe_stdin))
            // Ask the solver to print DONE, so we know when it is done
            .and_then(|_| writeln!(&smt_pipe_stdin, "(echo \"{}\")", DONE))
            .and_then(|_| smt_pipe_stdin.flush())
            // The solver process could die unexpectedly.  In that case, we die too:
            .expect("IO error: failure when sending data to solver process across pipe");
    }
    // Exit when the other side closes the channel
}

/// A separate thread read data from the SMT solver over a pipe.
fn reader_thread(
    recv_requests: Receiver<BufReader<ChildStdout>>,
    responses: Sender<(BufReader<ChildStdout>, Vec<String>)>,
    solver: SmtSolver,
) {
    while let Ok(mut smt_pipe_stdout) = recv_requests.recv() {
        let mut lines = Vec::new();
        let mut empty_lines = 0;
        loop {
            let mut line = String::new();
            smt_pipe_stdout
                .read_line(&mut line)
                // The solver process could die unexpectedly.  In that case, we die too:
                .expect("IO error: failure when receiving data from solver process across pipe");
            line = line.replace("\n", "").replace("\r", "");
            if line == "" {
                empty_lines += 1;
            } else {
                empty_lines = 0;
                if line
                    == match solver {
                        SmtSolver::Z3 | SmtSolver::OxiZ => DONE,
                        SmtSolver::Cvc5 => DONE_QUOTED,
                        SmtSolver::Adsmt => DONE,
                    }
                {
                    responses
                        .send((smt_pipe_stdout, lines))
                        .expect("internal error: solver reader thread failure");
                    break;
                }
            }
            if empty_lines > 2 {
                panic!("Got too many empty lines!");
            }
            lines.push(line);
        }
    }
}

/// Builds the per-solver argv that [`SmtProcess::launch`] hands to
/// `std::process::Command`.
///
/// For [`SmtSolver::Adsmt`] this is the §3.5.I integration point.  Two env
/// vars opt the active backend into the cross-process artefact handoff that
/// the verus-fork ack of `.local-replies-from/adsmt/2026-06-04-3.1-aot-prelude-bank-self-initiate.md`
/// and the §3.5 design at
/// `.local-requests-to/adsmt/2026-06-04-3.5-jit-on-aot-prelude.md` describe:
///
/// - `VERUS_ADSMT_AOT_LUART` — path to a `.luart` (v0) or `.luart-cdcl` (v1)
///   artefact baked by `lu-smt --aot-bake [--aot-include-cdcl]`.  When set
///   to an existing file, threads `--aot-load <path>` so the prelude is
///   pre-asserted before the per-query stream starts.
/// - `VERUS_ADSMT_JIT_TRACE` — path to a `.lutrace` (v0 / v1) trace emitted
///   by `lu-smt --jit-trace-emit`.  When set to an existing file, threads
///   `--jit-trace-load <path>` so the §3.5.F gate evaluates the trace's
///   guards before every per-query `(check-sat)`.
///
/// Both vars are best-effort: an unset var, an empty string, or a path that
/// no longer exists is skipped silently.  When neither resolves, the argv is
/// empty and lu-smt falls through to its regular streaming-stdin path —
/// identical to the pre-§3.5.I behaviour.
///
/// **Activation caveat.**  verus's existing SMT emission writes the whole
/// prelude to lu-smt's stdin every session (`vir::prelude::prelude`).  When
/// `VERUS_ADSMT_AOT_LUART` resolves, lu-smt accepts the duplicated
/// declarations + assertions without error but pays the asserting work
/// twice — measured at ~2× the streaming-only wall on the `verus_smoke`
/// fixture.  Setting `VERUS_ADSMT_AOT_LUART` is only a net win once the
/// §3.5.H vargo hook (or an equivalent verus-side prelude-suppression
/// flag gated on the same env var) elides the prelude from the per-query
/// stdin payload.  The argv threading lands now so the engine side has a
/// working pull-target as soon as that gate ships.
fn solver_argv(solver: &SmtSolver) -> Vec<String> {
    match solver {
        SmtSolver::Z3 => vec!["-smt2".into(), "-in".into()],
        SmtSolver::OxiZ => vec![
            // oxiz-cli reads SMT-LIB2 from stdin when no input
            // file is given; `--quiet` suppresses progress
            // diagnostics so the only stdout lines are the
            // verdict + `(echo)` sentinel responses.
            "--quiet".into(),
        ],
        SmtSolver::Cvc5 => vec![
            "--no-interactive".into(),    // We don't need a human interface
            "--produce-models".into(),    // Needed for error reporting
            "--quant-dsplit=none".into(), // Recommended by Andrew Reynolds (@ajreynol)
            "--no-cbqi".into(),           // Recommended by Andrew Reynolds (@ajreynol)
            "--user-pat=strict".into(),   // Recommended by Andrew Reynolds (@ajreynol)
        ],
        SmtSolver::Adsmt => {
            // lu-smt reads SMT-LIB2 from stdin when no input file is given
            // (adsmt-cli main.rs).  §3.5.I optional add-ons:
            let mut args: Vec<String> = Vec::new();
            if let Ok(path) = std::env::var("VERUS_ADSMT_AOT_LUART") {
                if !path.is_empty() && std::path::Path::new(&path).exists() {
                    args.push("--aot-load".into());
                    args.push(path);
                }
            }
            if let Ok(path) = std::env::var("VERUS_ADSMT_JIT_TRACE") {
                if !path.is_empty() && std::path::Path::new(&path).exists() {
                    args.push("--jit-trace-load".into());
                    args.push(path);
                }
            }
            // P2a cert-emit producer (the Y4 R7.11 `Verus -> adsmt-cert ->
            // Isabelle/Rocq` bridge).  `ADSMT_CERT_DIR` threads lu-smt's
            // rc.32 `--emit-cert-dir <DIR>`, which writes one
            // `<seq>.cert.<ext>` per `unsat` `(check-sat)` in the canonical
            // `adsmt-cert::Certificate` wire the `adsmt-emit` runtime reads.
            // `VERUS_ADSMT_CERT_FORMAT` (cbor|json) picks the wire; lu-smt
            // defaults to cbor (the emitters' default), so we only thread it
            // when set.  The dir is created if absent so lu-smt can write.
            if let Ok(dir) = std::env::var("ADSMT_CERT_DIR") {
                if !dir.is_empty() {
                    let _ = std::fs::create_dir_all(&dir);
                    args.push("--emit-cert-dir".into());
                    args.push(dir);
                    if let Ok(fmt) = std::env::var("VERUS_ADSMT_CERT_FORMAT") {
                        if !fmt.is_empty() {
                            args.push("--emit-cert-format".into());
                            args.push(fmt);
                        }
                    }
                }
            }
            args
        }
    }
}

impl SmtProcess {
    pub fn launch(solver: &SmtSolver, transcript_log: Option<Box<dyn std::io::Write>>) -> Self {
        let solver_info = SolverInfo::new(solver);
        let mut child = match std::process::Command::new(solver_info.executable())
            .args(solver_argv(solver))
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
        {
            Ok(child) => child,
            Err(err) => {
                let executable = solver_info.executable();
                let var = solver_info.env_path_var;
                let name = solver_info.executable_name;
                // Say where the solver was looked for. As in `std::process::Command`, a name
                // without a separator is searched for (in the PATH), and anything else is a path;
                // a relative path is resolved against the current directory, which is not
                // `source/` for every caller (a test runs in its package's directory).
                let set = match std::env::var_os(var) {
                    Some(value) if value.to_str().is_none() => {
                        format!("{var} is set but is not valid UTF-8, so it was ignored")
                    }
                    Some(value) if value.is_empty() => format!("{var} is set but empty"),
                    Some(_) => format!("from {var}"),
                    None => format!("{var} is not set"),
                };
                let lookup = if executable.is_empty() {
                    String::new()
                } else if !executable.contains(std::path::is_separator) {
                    if cfg!(windows) {
                        "searched in the program's directory, the system directories and the PATH"
                            .to_string()
                    } else {
                        "searched in the PATH".to_string()
                    }
                } else if std::path::Path::new(&executable).is_relative() {
                    match std::env::current_dir() {
                        Ok(dir) => format!("relative to the current directory `{}`", dir.display()),
                        Err(_) => "relative to the current directory".to_string(),
                    }
                } else {
                    String::new()
                };
                let detail = if lookup.is_empty() { set } else { format!("{set}; {lookup}") };
                let message = format!(
                    "error: could not execute {name} process at `{executable}` ({detail}): {err}"
                );
                let help = if std::env::var_os(var).is_some() {
                    format!(
                        "help: {var} must be the path of the {name} executable (or a name to search for in the PATH)"
                    )
                } else {
                    format!(
                        "help: {name} needs to be in the PATH, or the environment variable {var} must be set to the path of the {name} executable"
                    )
                };
                // In a test binary, `exit` would also discard the output libtest has captured, so
                // the message would never be shown: fail the test with it instead.
                if cfg!(test) {
                    panic!("{}\n{}", message, help);
                }
                eprintln!("{}", message.red());
                eprintln!("{}", help);
                std::process::exit(128);
            }
        };
        let smt_pipe_stdout = BufReader::new(child.stdout.take().expect("take stdout"));
        let child_stdin = child.stdin.take().expect("take stdin");
        let (requests_sender, requests_receiver) = channel();
        let (responses_sender, responses_receiver) = channel();
        let (recv_responses_sender, recv_responses_receiver) = channel();
        let solver_clone = solver.clone();
        std::thread::spawn(move || writer_thread(requests_receiver, child_stdin));
        std::thread::spawn(move || {
            reader_thread(recv_responses_receiver, responses_sender, solver_clone)
        });
        SmtProcess {
            requests: Some(requests_sender),
            responses_buf_recv: Some((smt_pipe_stdout, responses_receiver)),
            recv_requests: recv_responses_sender,
            child: child,
            transcript_log,
        }
    }

    pub(crate) fn set_transcript_log(&mut self, writer: Box<dyn std::io::Write>) {
        self.transcript_log = Some(writer);
    }

    /// Send commands to the solver, wait for acknowledgement, and return responses
    pub(crate) fn send_commands(&mut self, commands: Vec<u8>) -> Vec<String> {
        self.send_commands_async(commands).wait()
    }

    /// Send commands to the solver
    pub(crate) fn send_commands_async<'a>(&'a mut self, commands: Vec<u8>) -> CommandsHandle<'a> {
        // Send request to writer thread
        if let Some(writer) = &mut self.transcript_log {
            writeln!(writer, ";;;>>> QUERY").unwrap();
            writer.write_all(&commands).unwrap();
            writeln!(writer, ";;;<<<").unwrap();
            writer.flush().unwrap();
        }
        self.requests
            .as_mut()
            .unwrap()
            .send(commands)
            .expect("internal error: failed to send to writer thread");

        let (smt_pipe_stdout, receiver) = self
            .responses_buf_recv
            .take()
            .expect("internal error: wait on the CommandsHandle first");

        // Send read request to reader thread
        self.recv_requests
            .send(smt_pipe_stdout)
            .expect("internal error: failed to send to reader thread");

        CommandsHandle { smt_process: self, receiver }
    }
}

pub struct CommandsHandle<'a> {
    smt_process: &'a mut SmtProcess,
    receiver: std::sync::mpsc::Receiver<(BufReader<ChildStdout>, Vec<String>)>,
}

impl<'a> CommandsHandle<'a> {
    fn log_result(&mut self, result: &Vec<String>) {
        if let Some(writer) = &mut self.smt_process.transcript_log {
            writeln!(writer, ";;;>>> RESPONSE").unwrap();
            for line in result {
                writeln!(writer, "{}", line).unwrap();
            }
            writeln!(writer, ";;;<<<").unwrap();
            writer.flush().unwrap();
        }
    }

    pub fn wait(mut self) -> Vec<String> {
        let (smt_pipe_stdout, result) =
            self.receiver.recv().expect("internal error: solver reader thread failure");
        self.log_result(&result);
        self.smt_process.responses_buf_recv = Some((smt_pipe_stdout, self.receiver));
        result
    }

    pub fn wait_timeout(mut self, timeout: std::time::Duration) -> Result<Vec<String>, Self> {
        match self.receiver.recv_timeout(timeout) {
            Ok((smt_pipe_stdout, result)) => {
                self.log_result(&result);
                self.smt_process.responses_buf_recv = Some((smt_pipe_stdout, self.receiver));
                Ok(result)
            }
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => Err(self),
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                panic!("internal error: solver reader thread disconnected")
            }
        }
    }
}

impl Drop for SmtProcess {
    fn drop(&mut self) {
        // send EOF to stdin
        std::mem::drop(self.requests.take());
        if let Err(e) = self.child.wait() {
            panic!("smt process exited with error: {:?}", e);
        }
    }
}
