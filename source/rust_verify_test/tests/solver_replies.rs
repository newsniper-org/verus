#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// A reply of the SMT solver that Verus does not expect (an error the solver reports, or an
// `unknown` for a reason that Verus does not recognize) is reported as an error at the query,
// which is not proved. Both used to panic the verifier.

const REJECTED: &str = "unknown parameter 'bogus_option_xyz'";

test_verify_one_file_with_options! {
    // Z3 rejects an option that it does not know with an error that runs over many lines (the
    // list of the legal parameters), in its reply to the next command that Verus sends: the
    // request for its statistics, which could not be parsed (a panic in
    // `air::parser::parse_sexpression`, "IllegalChrInString")
    #[test] smt_option_rejected_by_solver ["--smt-option smt.bogus_option_xyz=true"] => verus_code! {
        proof fn p(x: int)
            requires
                x > 0,
        {
            assert(x >= 1);
        }
    } => Err(err) => {
        assert_eq!(err.errors.len(), 1);
        assert!(err.errors[0].message.contains("not proved"));
        assert!(err.errors[0].message.contains(REJECTED));
    }
}

test_verify_one_file_with_options! {
    // -V triage checks the failed query again, in a solver process of its own, which reports the
    // same error: a note, and the error of the query is unchanged
    #[test] smt_option_rejected_by_solver_triage ["--smt-option smt.bogus_option_xyz=true", "-V triage"] => verus_code! {
        proof fn p(x: int)
            requires
                x > 0,
        {
            assert(x >= 1);
        }
    } => Err(err) => {
        assert_eq!(err.errors.len(), 1);
        assert!(err.errors[0].message.contains(REJECTED));
        assert!(
            err.notes
                .iter()
                .any(|n| n.message.starts_with("triage") && n.message.contains(REJECTED))
        );
    }
}

const NEEDS_SEARCH: &str = verus_code_str! {
    proof fn needs_search(a: int, b: int, c: int)
        requires
            a == 1 || a == 2,
            b == 1 || b == 2,
            c == 1 || c == 2,
            a != b,
            b != c,
    {
        assert(a == c);
    }
};

test_verify_one_file! {
    #[test] needs_search_verifies NEEDS_SEARCH.to_string() => Ok(())
}

test_verify_one_file_with_options! {
    // with `smt.max_conflicts` 0, Z3 gives up at the first conflict and answers `unknown` with the
    // reason "max-conflicts-reached", which Verus does not recognize (a panic, "unexpected output
    // from solver"). The assertion holds, but it is not proved.
    #[test] unknown_for_unrecognized_reason ["--smt-option smt.max_conflicts=0"] => NEEDS_SEARCH.to_string() => Err(err) => {
        assert_eq!(err.errors.len(), 1);
        assert!(err.errors[0].message.contains("not proved"));
        assert!(err.errors[0].message.contains("max-conflicts-reached"));
    }
}
