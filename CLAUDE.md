# Working on this fork (branch `fip-refactor`)

This is a fork of Verus. `fip-refactor` is the fork's `fip` branch (exec allocation counting,
`#[verifier::fip]`/fbip/strict, tactics, floats in `bit_vector`) moved to Z3 5.4.2.
`FIP_REFACTOR_TODOS.md` lists what remains for FIP/FBIP; `source/docs/guide/src/fork-changes.md`
lists how the fork differs from upstream.

## Reporting

- Report to the maintainer in Korean (code identifiers, commands and paths stay as they are).
- Report outcomes as they are: if a test fails, say so with the output; if a step was skipped, say
  that.

## Build

```sh
cd source
source ../tools/activate        # builds vargo
vargo build --release
```

- Z3: Verus checks that the solver reports version 5.4.2 (`cargo-verus-toolchains`'s
  `Z3_VERSION`). It takes `VERUS_Z3_PATH`, else `source/z3`.
  - In the cloud environment it is `/opt/verus-tools/z3`, a static (musl) build of Z3's nightly
    at commit 433f6dc. Z3's own nightly build needs glibc 2.43 and does not run on Ubuntu 24.04.
  - If `/opt/verus-tools/z3` is missing (the project files were not mounted while the setup script
    ran), run `bash tools/cloud/setup.sh` again (with `sudo` if you are not root). It installs the
    first of `z3-musl-{snmalloc,rpmalloc,scudo,mallocng}[.xz]` in `/mnt/project-files` whose
    decompressed binary has one of the sha256 checksums it lists (the checksums are of the binaries,
    not of the `.xz` files).
  - 5.4.2 was never released: Z3 released 5.5.0 on 2026-12-05 and its nightly moved to 5.5.x, so
    `source/tools/get-z3.sh` (which downloads the 5.4.2 nightly) no longer finds it. The tested
    build is the one from commit 433f6dc.
  - `source/tools/build-z3.sh` builds that commit from source (git, cmake, ninja; about 13 minutes
    on 4 cores) and puts it at `source/z3` (`z3.exe` on Windows; `Z3_CMAKE_GENERATOR` picks another
    CMake generator). CI's `z3` job does this once per platform (Linux, macOS x86_64, Windows; cached).
- vargo copies `VERUS_Z3_PATH` into `source/target-verus/release/z3`, which later runs use. After
  a run with another Z3, put the right binary back, and check it by size or checksum: a wrapper
  or another build can report the same version (the musl build prints no build hashcode at all).
  - Cloud, `/opt/verus-tools/z3` (musl, snmalloc): 47240736 bytes, sha256
    `e73a55b8d784daa3f70a7103e8d56479d2bcb832ab4e76e346d5f42be3a17671`.
  - Local, Z3's 433f6dc nightly for Linux x64: 47158296 bytes, sha256
    `c1c402318011caa942e5b9b578bdff9aacabdbb846843620f859ba7508819da8`; `--version` shows
    `build hashcode 433f6dc34c1b92a9d3e4aa53fb5a7b9952788809`.
- cvc5 1.3.4: `VERUS_CVC5_PATH` (cloud: `/opt/verus-tools/cvc5`), or `source/tools/get-cvc5.sh`.
- Formatting: `vargo fmt` needs the fork's verusfmt, which knows the fork's syntax (`allocates`,
  `deallocates`, ..): build `newsniper-org/verusfmt` (branch `fip`) with
  `cargo build --release` and put `target/release` first on `PATH`.

## Tests

- One test file: `vargo test --release -p rust_verify_test --test <file> -- --test-threads=2`.
- The whole suite in a cloud session: run `tools/cloud/test-chunks.sh <chunk>` for each name that
  `tools/cloud/test-chunks.sh list` prints, one after another. Each chunk stays under the 30-minute
  limit for a background command. Never run two vargo builds or tests at once in one checkout:
  their `test_inputs` directories collide.
- `touch source/rust_verify_test/tests/examples.rs` before a run that should pick up changed
  examples.
- A change must pass the tests it touches, and the whole suite before it is pushed.

## Commits and branches

- End commit messages with `Assisted-by: Claude Code:<model id>` (no `Co-Authored-By`).
- Never commit files whose names start with `.local-`. Pull request text is written by the
  maintainer.
- A rebased branch: first push the old head as `<branch>-pre-rebase-<first 7 of its sha>`, then
  `git push --force-with-lease`.
- Branches ending in `-beta` are frozen: no commits, no rebases.
- Commit and push often: a cloud sandbox that cannot be resumed starts again from a fresh clone.

## Soundness and proofs

- Never make a proof pass with `assume`, `admit` or `external_body`. A new trusted specification
  (`assume_specification`, an axiom) quotes the guarantee it relies on (Rust's documentation with
  file and line, or IEEE 754) in a comment.
- A claim about every f64 value (or any space too large to enumerate) is shown by splitting all
  cases into a few classes that together cover every case, and closing each class with a proof (or,
  for a small class, by checking all of its members). Sampling is never the argument.
- A soundness hole found in code that has been delivered is fixed first, with a regression test
  for the exact repro, and reported to the maintainer at once.
- Proof changes must hold on Z3 5.4.2. The fork's `fip` branch still pins Z3 4.16.0; a fix meant
  for `fip` too must pass on both.
