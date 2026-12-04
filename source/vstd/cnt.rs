//! (fork) Counts that the external checker `verus-cnt` checks on the export that
//! `-V emit-cnt` writes: reference count increments (`clone`) and decrements (drops) of `Rc` and
//! of `Arc`.
//!
//! **Verus does not check these counts.** Each marker below is `true`, so writing one in an
//! `ensures` clause changes nothing that Verus verifies; the exporter reads it as the
//! function's bound on the label, and `verus-cnt check` decides it (outside Verus's trusted
//! base).
#[allow(unused_imports)]
use super::prelude::*;

verus! {

/// What is counted
pub enum RcLabel {
    /// `Rc` reference count increments (`<Rc<T, A> as Clone>::clone`)
    RcDup,
    /// `Rc` reference count decrements (dropping an `Rc`, also inside another value's drop glue)
    RcDrop,
    /// `Arc` reference count increments (`<Arc<T, A> as Clone>::clone`)
    ArcDup,
    /// `Arc` reference count decrements (dropping an `Arc`)
    ArcDrop,
}

/// The function performs between `lo` and `hi` operations of `label` (checked by `verus-cnt`,
/// not by Verus)
pub open spec fn counts(label: RcLabel, lo: int, hi: int) -> bool {
    true
}

/// The function performs at most `hi` operations of `label` (checked by `verus-cnt`, not by
/// Verus)
pub open spec fn counts_at_most(label: RcLabel, hi: int) -> bool {
    true
}

/// The function performs at least `lo` operations of `label` (checked by `verus-cnt`, not by
/// Verus)
pub open spec fn counts_at_least(label: RcLabel, lo: int) -> bool {
    true
}

/// Marks a `clone` of the `Rc` or `Arc` type `T` in exec code. `-V emit-cnt` puts a call of it in
/// a proof block next to each such clone (Verus treats the clone itself as the identity, so it
/// would not show in the export otherwise); it does nothing.
pub proof fn clone_event<T: ?Sized>() {
}

/// The `Rc` reference count decrements of dropping `v` (how the export names an amount that
/// depends on whether an `Rc` was the last reference; `verus-cnt` bounds it by `v`'s type)
pub uninterp spec fn drop_rc_drops<T>(v: T) -> nat;

/// The `Arc` reference count decrements of dropping `v` (as `drop_rc_drops`)
pub uninterp spec fn drop_arc_drops<T>(v: T) -> nat;

} // verus!
