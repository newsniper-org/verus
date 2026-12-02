use crate::automatic_derive::is_automatically_derived;
use crate::context::Context;
use crate::external::CrateItems;
use crate::rust_to_vir::State;
use crate::rust_to_vir_base::{mid_ty_const_to_vir, mk_visibility};
use crate::rust_to_vir_func::{CheckItemFnEither, FunctionOrConstInfo, check_item_fn};
use crate::rust_to_vir_path::def_id_to_vir_path_option;
use crate::unsupported_err;
use crate::util::{err_span, err_span_vec, vir_err_span_str};
use crate::verus_items::{self, MarkerItem, RustItem, VerusItem};
use indexmap::{IndexMap, IndexSet};
use rustc_hir::{ConstItemRhs, ImplItemKind, Item, QPath, Safety, TraitImplHeader, TraitRef};
use rustc_middle::ty::{AssocKind, GenericArgKind, TypingEnv};
use rustc_span::def_id::DefId;
use rustc_span::hygiene::MacroKind;
use rustc_span::{ExpnKind, Span, sym};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use vir::ast::{
    AssocTypeImpl, AssocTypeImplX, Dt, Fun, FunX, FunctionKind, Ident, Krate, KrateX, Mode, Path,
    Trait, TraitImpl, Typ, Typs, VirErr,
};

// Used to collect all needed external trait implementations
pub(crate) struct ExternalInfo {
    // all known local traits (both declared-in-verus and #[verifier::external_trait_specification])
    // TODO: include marker traits, once we're confident we can handle them
    pub(crate) local_trait_ids: Vec<DefId>,
    // all known traits (both declared-in-verus and #[verifier::external_trait_specification])
    pub(crate) trait_id_set: HashSet<DefId>,
    // all known datatypes (both declared-in-verus and #[verifier::external_type_specification])
    // bool flag is false for imported, true for new to this crate
    type_paths: HashMap<Path, bool>,
    // type_id_map[d] will be Some(b) if path(d) is in type_paths; otherwise None or absent
    // bool flag is false for imported, true for new to this crate
    type_id_map: HashMap<DefId, Option<bool>>,
    // all non-external trait impls
    pub(crate) internal_trait_impls: HashSet<DefId>,
    // all #[verifier::external_fn_specification] functions that implement a trait
    pub(crate) external_fn_specification_trait_method_impls: Vec<(DefId, rustc_span::Span)>,
    // For verifier::external_trait_extension(TSpec via TSpecImpl),
    // replace all "impl TSpecImpl" with "impl TSpec"
    pub(crate) external_trait_extension_impl_map: HashMap<Path, Path>,
    // the impls of `Structural` inside `verus!`, which `translate_impl` checked
    pub(crate) checked_structural_impls: HashSet<DefId>,
}

impl ExternalInfo {
    pub(crate) fn new() -> ExternalInfo {
        ExternalInfo {
            local_trait_ids: Vec::new(),
            trait_id_set: HashSet::new(),
            type_paths: HashMap::new(),
            type_id_map: HashMap::new(),
            internal_trait_impls: HashSet::new(),
            external_fn_specification_trait_method_impls: Vec::new(),
            external_trait_extension_impl_map: HashMap::new(),
            checked_structural_impls: HashSet::new(),
        }
    }

    // None if doesn't have type_id
    // Some(b) is has type id (b is false for imported, true for new to this crate)
    pub(crate) fn has_type_id<'tcx>(
        &mut self,
        ctxt: &Context<'tcx>,
        def_id: DefId,
    ) -> Option<bool> {
        match self.type_id_map.get(&def_id).copied() {
            None => {
                let path = def_id_to_vir_path_option(ctxt.tcx, &*ctxt.verus_items, def_id);
                let has = path.and_then(|p| self.type_paths.get(&p).copied());
                self.type_id_map.insert(def_id, has);
                has
            }
            Some(b) => b,
        }
    }
}

fn trait_impl_to_vir<'tcx>(
    ctxt: &Context<'tcx>,
    span: rustc_span::Span,
    path_span: rustc_span::Span,
    impl_def_id: DefId,
    hir_generics: Option<&'tcx rustc_hir::Generics<'tcx>>,
    external_info: &mut ExternalInfo,
    module_path: Path,
    auto_imported: bool,
    external_trait_blanket: bool,
) -> Result<Option<(Path, Typs, TraitImpl)>, VirErr> {
    let trait_polarity = ctxt.tcx.impl_polarity(impl_def_id);
    if trait_polarity == rustc_middle::ty::ImplPolarity::Negative {
        // Negative impls currently show up in two expected cases:
        // - Send
        // - Sync
        // and in one surprising case:
        // - Iterator
        //   - see https://github.com/rust-lang/rust/commit/1a8109253196064e26a427d9184874ae14c55f6e
        // Currently, we ignore negative impls;
        // trait_conflicts.rs should protect us from any overlap caused by ignoring negative impls
        // TODO: better handling of negative impls
        return Ok(None);
    }

    // Specialization (`default` items, `#![feature(specialization)]`): rustc lets a more specific
    // impl overlap a `default` one, but the model would use both (with `impl T for S<I>` and
    // `impl<C: Iterator> T for S<C> { default type X = bool; }`, `ensures false` verified). So a
    // trait impl of this crate may not be specializable. (std uses only `min_specialization`,
    // which cannot specialize associated types.)
    if impl_def_id.is_local() {
        let tcx = ctxt.tcx;
        let specializable = tcx.defaultness(impl_def_id).is_default()
            || tcx
                .associated_items(impl_def_id)
                .in_definition_order()
                .any(|item| tcx.defaultness(item.def_id).is_default());
        if specializable {
            return Err(vir::messages::error(
                &ctxt.spans.to_air_span(span),
                "Verus does not support specialization: a trait impl cannot be `default` or have `default` items",
            ));
        }
    }

    let hr = if auto_imported {
        // (an imported impl that Verus would use for more types than Rust does only goes to the
        // trait-conflict check, `collect_external_trait_impls`)
        None
    } else {
        higher_ranked_in_trait_impl(ctxt.tcx, impl_def_id, allow_fn_bounds(ctxt, impl_def_id))
    };
    if let Some(what) = hr {
        return Err(vir::messages::error(
            &ctxt.spans.to_air_span(span),
            format!(
                "a trait impl that Verus uses cannot have {}: Verus leaves out higher-ranked lifetimes, so it would use the impl also for types that do not satisfy them",
                what
            ),
        )
        .help("an elided lifetime in a bound, as in `C: Tr<&u8>`, is a `for<'a>` too; write the impl without it, or mark the impl `#[verifier::external]` so that Verus does not use it"));
    }

    let trait_ref = ctxt.tcx.impl_trait_ref(impl_def_id);
    let trait_did = trait_ref.skip_binder().def_id;
    let impl_paths = impl_dependency_paths(ctxt, impl_def_id, span)?;

    // If we have `impl X for Z<A, B, C>` then the list of types is [X, A, B, C].
    // We keep this full list, with the first element being the Self type X
    let mut types: Vec<Typ> = Vec::new();
    let args = trait_ref.skip_binder().args;
    for arg in args.iter() {
        match arg.kind() {
            GenericArgKind::Lifetime(_) => {}
            GenericArgKind::Type(ty) => {
                types.push(ctxt.mid_ty_to_vir(impl_def_id, span, &ty, None)?);
            }
            GenericArgKind::Const(cnst) => {
                types.push(mid_ty_const_to_vir(ctxt.tcx, Some(span), &cnst)?);
            }
        }
    }

    let types = Arc::new(types);
    let mut trait_path = ctxt.def_id_to_vir_path(trait_did);
    if let Some(spec) = external_info.external_trait_extension_impl_map.get(&trait_path) {
        trait_path = spec.clone();
    }
    let (typ_params, typ_bounds) = crate::rust_to_vir_base::check_generics_bounds_no_polarity(
        ctxt.tcx,
        &ctxt.verus_items,
        span,
        hir_generics,
        impl_def_id,
        Some(&mut *ctxt.diagnostics.borrow_mut()),
    )?;
    let impl_path = ctxt.def_id_to_vir_path(impl_def_id);
    let trait_impl = vir::ast::TraitImplX {
        impl_path: impl_path.clone(),
        typ_params,
        typ_bounds,
        trait_path: trait_path.clone(),
        trait_typ_args: types.clone(),
        trait_typ_arg_impls: ctxt.spanned_new(path_span, impl_paths),
        owning_module: Some(module_path),
        auto_imported,
        external_trait_blanket,
        has_auto_trait_bounds: crate::rust_to_vir_func::has_auto_trait_bounds(
            ctxt.tcx,
            impl_def_id,
        ),
    };
    let trait_impl = ctxt.spanned_new(span, trait_impl);
    Ok(Some((trait_path, types, trait_impl)))
}

fn translate_assoc_type<'tcx>(
    ctxt: &Context<'tcx>,
    name: Ident,
    impll_generics_span: Span,
    impll_generics: Option<&'tcx rustc_hir::Generics<'tcx>>,
    impl_item_span: Span,
    impl_item_id: DefId,
    impl_def_id: DefId,
    trait_path: Path,
    trait_typ_args: Typs,
) -> Result<AssocTypeImpl, VirErr> {
    let impl_path = ctxt.def_id_to_vir_path(impl_def_id);
    let trait_ref = ctxt.tcx.impl_trait_ref(impl_def_id);
    let ty = ctxt.tcx.type_of(impl_item_id).skip_binder();
    let typ = ctxt.mid_ty_to_vir(impl_item_id, impl_item_span, &ty, None)?;
    let (typ_params, typ_bounds) = crate::rust_to_vir_base::check_generics_bounds_no_polarity(
        ctxt.tcx,
        &ctxt.verus_items,
        impll_generics_span,
        impll_generics,
        impl_def_id,
        Some(&mut *ctxt.diagnostics.borrow_mut()),
    )?;

    let ai = ctxt.tcx.associated_item(impl_item_id);
    let assoc_def_id = ai.trait_item_def_id().unwrap();
    let bounds = ctxt.tcx.item_bounds(assoc_def_id);
    let assoc_generics = ctxt.tcx.generics_of(assoc_def_id);
    let mut assoc_args: Vec<rustc_middle::ty::GenericArg> = ctxt
        .tcx
        .normalize_erasing_regions(
            TypingEnv::post_analysis(ctxt.tcx, impl_item_id),
            trait_ref.instantiate_identity(),
        )
        .args
        .into_iter()
        .collect();
    for p in &assoc_generics.own_params {
        let e = rustc_middle::ty::EarlyParamRegion {
            //def_id: p.def_id,
            index: assoc_generics.param_def_id_to_index(ctxt.tcx, p.def_id).expect("param_def"),
            name: p.name,
        };
        let r = rustc_middle::ty::Region::new_early_param(ctxt.tcx, e);
        assoc_args.push(rustc_middle::ty::GenericArg::from(r));
    }
    let inst_bounds = bounds.instantiate(ctxt.tcx, &*assoc_args);
    let typing_env = TypingEnv::post_analysis(ctxt.tcx, impl_item_id);
    let inst_bounds = ctxt.tcx.normalize_erasing_regions(typing_env, inst_bounds);

    // Include the instantiated bounds of selected impls, not just the impls themselves.
    let impl_paths = crate::rust_to_vir_base::get_impl_paths_for_clauses(
        ctxt.tcx,
        &ctxt.verus_items,
        impl_item_id,
        inst_bounds.into_iter().map(|clause| (None, clause)).collect(),
        None,
        impl_item_span,
    )?;

    let assocx = AssocTypeImplX {
        name,
        impl_path: impl_path.clone(),
        typ_params,
        typ_bounds,
        trait_path,
        trait_typ_args,
        typ,
        impl_paths,
    };
    Ok(ctxt.spanned_new(impl_item_span, assocx))
}

/// A trait default method declared with `#[verus_spec(with ...)]` becomes two trait methods:
/// `_VERUS_VERIFIED_f` (verified, called by `proof_with!` in the verification run) and `f`
/// (called in the compiled program).
/// An impl that overrides one of them would make the verified and compiled programs
/// dispatch to different functions, and the generated twins cannot be used as an
/// override either (the unverified twin has `requires false`), so reject overriding them.
fn check_verus_spec_with_overrides<'tcx>(
    ctxt: &Context<'tcx>,
    impl_def_id: DefId,
    trait_def_id: DefId,
) -> Result<(), Vec<VirErr>> {
    let tcx = ctxt.tcx;
    // trait item -> overriding impl item
    let overridden: HashMap<DefId, DefId> = tcx
        .associated_items(impl_def_id)
        .in_definition_order()
        .filter_map(|a| a.trait_item_def_id().map(|t| (t, a.def_id)))
        .collect();
    let trait_items = tcx.associated_items(trait_def_id);
    for verified in trait_items.in_definition_order() {
        if !matches!(verified.kind, AssocKind::Fn { .. }) {
            continue;
        }
        let verified_name = verified.name();
        let Some(name) =
            verified_name.as_str().strip_prefix(crate::rust_to_vir_expr::VERUS_VERIFIED_PREFIX)
        else {
            continue;
        };
        let Some(compiled) = trait_items
            .filter_by_name_unhygienic(rustc_span::Symbol::intern(name))
            .find(|a| matches!(a.kind, AssocKind::Fn { .. }))
        else {
            continue;
        };
        if let Some(impl_item) =
            overridden.get(&verified.def_id).or_else(|| overridden.get(&compiled.def_id))
        {
            return err_span_vec(
                tcx.def_span(*impl_item),
                format!(
                    "cannot override `{}`: a trait method declared with `#[verus_spec(with ...)]` cannot be overridden",
                    tcx.def_path_str(compiled.def_id)
                ),
            );
        }
    }
    Ok(())
}

pub(crate) fn translate_impl<'tcx>(
    ctxt: &Context<'tcx>,
    state: &mut State,
    vir: &mut KrateX,
    infos: &mut Vec<FunctionOrConstInfo<'tcx>>,
    item: &'tcx Item<'tcx>,
    impll: &rustc_hir::Impl<'tcx>,
    module_path: Path,
    crate_items: &CrateItems,
    attrs: &[rustc_hir::Attribute],
    no_erasure_needed: &mut Vec<DefId>,
) -> Result<(), Vec<VirErr>> {
    let impl_def_id = item.owner_id.to_def_id();
    let impl_path = ctxt.def_id_to_vir_path(impl_def_id);

    if let Some(TraitImplHeader { trait_ref: TraitRef { path, hir_ref_id: _ }, safety, .. }) =
        impll.of_trait
    {
        let trait_def_id = path.res.def_id();

        check_verus_spec_with_overrides(ctxt, impl_def_id, trait_def_id)?;

        let rust_item = verus_items::get_rust_item(ctxt.tcx, trait_def_id);
        if matches!(rust_item, Some(RustItem::Fn | RustItem::FnOnce | RustItem::FnMut)) {
            return err_span_vec(
                item.span,
                "Verus does not currently support implementing this trait via an `impl` block",
            );
        }

        let verus_item = ctxt.verus_items.id_to_name.get(&trait_def_id);

        if *safety != Safety::Safe {
            if matches!(rust_item, Some(RustItem::Send)) {
                return err_span_vec(item.span, "unsafe impl for `Send` is not allowed");
            }
            if matches!(rust_item, Some(RustItem::Sync)) {
                return err_span_vec(item.span, "unsafe impl for `Sync` is not allowed");
            }
        }

        let ignore = if let Some(VerusItem::Marker(MarkerItem::Structural)) = verus_item {
            let ty = {
                // TODO extract to rust_to_vir_base, or use
                // https://doc.rust-lang.org/nightly/nightly-rustc/rustc_typeck/fn.hir_ty_to_ty.html
                // ?
                let def_id = match impll.self_ty.kind {
                    rustc_hir::TyKind::Path(QPath::Resolved(None, path)) => path.res.def_id(),
                    _ => {
                        return err_span_vec(
                            item.span,
                            "`Structural` can only be implemented for struct or enum types",
                        );
                    }
                };
                ctxt.tcx.type_of(def_id).skip_binder()
            };
            // (fork) The check that upstream did here, `is_structural_eq_shallow` with `!` for every
            // type parameter, is left out: the derive check below does the same at the impl's own
            // type, and the `!` instance made rustc ICE for a const-generic type and rejected
            // types whose parameters have bounds `!` does not meet (`T: Tr`).
            let rustc_middle::ty::TyKind::Adt(def, _) = ty.kind() else {
                return err_span_vec(
                    item.span,
                    "`Structural` can only be implemented for struct or enum types",
                );
            };
            if def.is_union() {
                return err_span_vec(
                    item.span,
                    "`Structural` can only be implemented for struct or enum types",
                );
            }
            // SMT equality includes ghost and tracked fields, whereas executable
            // equality cannot observe their erased updates.
            for field in def.all_fields() {
                if let Some(field_id) = field.did.as_local() {
                    let attrs = ctxt.tcx.hir_attrs(ctxt.tcx.local_def_id_to_hir_id(field_id));
                    if crate::attributes::get_mode(Mode::Exec, attrs) != Mode::Exec {
                        return err_span_vec(
                            ctxt.tcx.def_span(field.did),
                            "`Structural` types cannot have ghost or tracked fields",
                        );
                    }
                }
            }
            // Exec `==` on a `Structural` type is SMT equality, while the compiled `==` calls the
            // type's `PartialEq`. So at the impl's own type, `Self: PartialEq<Self>` must hold and
            // rustc must select the built-in derive for it (checked by the impl's expansion, not
            // by `#[automatically_derived]` or the `StructuralPartialEq` marker, which can both be
            // written by hand). Then coherence rules out every other impl that could serve
            // `S<..> == S<..>` at an instance this impl covers, however its header is written
            // (`<u8 as Tr>::A`, an alias, a projection in `Rhs`), and also hand-written impls on
            // `&S`, `Box<S>` and the other fundamental wrappers, which then overlap core's
            // blanket impls. Earlier versions checked the derive only at `S<!>`, or listed the
            // hand-written impls by their unnormalized headers; both let
            // `unsafe impl Structural for S<NotEq>` (with a `PhantomData<NotEq>` field, and
            // `NotEq` not `PartialEq`) verify `ensures false` next to a hand-written `PartialEq`
            // on `S<NotEq>`, `&S<NotEq>`, `Box<S<NotEq>>` or `<u8 as Tr>::A`.
            // A where-clause `T: Structural` provides `T: PartialEq` here: every `Structural` type
            // has the derived `PartialEq` by this check, or is one of builtin's types whose
            // `PartialEq` compares its components.
            // (with `specialization`, a hand-written `default impl<T> PartialEq for S<T>` can be the
            // parent of the derived impl, whose `ne` it then provides: compiled `!=` called it,
            // while Verus makes exec `!=` on a `Structural` type SMT disequality. A `PartialEq`
            // impl for `S` can only be in `S`'s crate, so checking this crate's features suffices.)
            if ctxt.tcx.features().enabled(rustc_span::sym::specialization)
                || ctxt.tcx.features().enabled(rustc_span::sym::min_specialization)
            {
                return err_span_vec(
                    item.span,
                    "`Structural` cannot be implemented in a crate that enables `specialization` or `min_specialization` (a specializing `PartialEq` impl could give the derived one another `ne`)",
                );
            }
            let partial_eq = ctxt.tcx.lang_items().eq_trait().expect("PartialEq trait");
            let is_derived_partial_eq = |impl_id: rustc_span::def_id::DefId| -> bool {
                let expansion = ctxt.tcx.def_span(impl_id).ctxt().outer_expn_data();
                match (expansion.kind, expansion.macro_def_id) {
                    (ExpnKind::Macro(MacroKind::Derive, _), Some(macro_id)) => {
                        rustc_hir::find_attr!(ctxt.tcx, macro_id,
                            RustcBuiltinMacro { builtin_name, .. } =>
                                builtin_name.unwrap_or_else(|| ctxt.tcx.item_name(macro_id))
                        ) == Some(sym::PartialEq)
                    }
                    _ => false,
                }
            };
            let derived_partial_eq = {
                use crate::rustc_infer::infer::TyCtxtInferExt;
                use crate::rustc_trait_selection::infer::InferCtxtExt as _;
                use rustc_middle::ty::Upcast;
                let tcx = ctxt.tcx;
                let structural_trait = *ctxt
                    .verus_items
                    .name_to_id
                    .get(&VerusItem::Marker(MarkerItem::Structural))
                    .expect("Structural");
                let self_ty = tcx.erase_and_anonymize_regions(
                    tcx.type_of(impl_def_id).instantiate_identity().skip_normalization(),
                );
                let base_env = tcx.param_env(impl_def_id);
                // (a where-clause `Self: PartialEq<..>` would be selected instead of the derive, so
                // it is left out: the derive must give it)
                let is_self_partial_eq = |c: rustc_middle::ty::Clause<'tcx>| {
                    c.as_trait_clause().is_some_and(|tp| {
                        tp.def_id() == partial_eq
                            && tcx.erase_and_anonymize_regions(tp.skip_binder().self_ty())
                                == self_ty
                    })
                };
                let mut clauses: Vec<rustc_middle::ty::Clause<'_>> =
                    base_env.caller_bounds().filter(|c| !is_self_partial_eq(*c)).collect();
                for c in base_env.caller_bounds() {
                    if let Some(tp) = c.as_trait_clause() {
                        // (a higher-ranked `for<'a> X<'a>: Structural` is left out)
                        if tp.def_id() == structural_trait
                            && let Some(tp) = tp.no_bound_vars()
                        {
                            let t = tp.self_ty();
                            clauses.push(
                                rustc_middle::ty::TraitRef::new(tcx, partial_eq, [t, t])
                                    .upcast(tcx),
                            );
                        }
                    }
                }
                let param_env = rustc_middle::ty::ParamEnv::new(tcx, clauses);
                let infcx =
                    tcx.infer_ctxt().build(rustc_middle::ty::TypingMode::non_body_analysis());
                let holds = infcx
                    .type_implements_trait(partial_eq, [self_ty, self_ty], param_env)
                    .must_apply_modulo_regions();
                holds && {
                    let trait_ref =
                        rustc_middle::ty::TraitRef::new(tcx, partial_eq, [self_ty, self_ty]);
                    let typing_env = TypingEnv::new(
                        param_env,
                        rustc_middle::ty::TypingMode::non_body_analysis(),
                    );
                    match tcx.codegen_select_candidate(rustc_middle::ty::PseudoCanonicalInput {
                        typing_env,
                        value: trait_ref,
                    }) {
                        Ok(rustc_middle::traits::ImplSource::UserDefined(u)) => {
                            is_derived_partial_eq(u.impl_def_id)
                        }
                        _ => false,
                    }
                }
            };
            if !derived_partial_eq {
                return err_span_vec(
                    item.span,
                    "`Structural` requires a built-in derived `PartialEq` implementation at the impl's own type (`Self: PartialEq<Self>` must hold there and be the derive; for a type parameter `T`, a `T: Structural` bound provides `T: PartialEq`)",
                );
            }
            // Each field must be `Structural` too, at the impl's own type (the derive asserts it
            // with `AssertParamIsStructural`, which a hand-written impl does not have): with a
            // field whose `PartialEq` returns `false`, or `unsafe impl Structural for S<NotEq>`
            // next to a hand-written `impl PartialEq for S<NotEq>` (the check above is at `!`),
            // exec `==` was SMT equality and `ensures false` verified
            {
                use crate::rustc_trait_selection::infer::InferCtxtExt;
                use crate::rustc_trait_selection::infer::TyCtxtInferExt;
                let tcx = ctxt.tcx;
                let structural = *ctxt
                    .verus_items
                    .name_to_id
                    .get(&VerusItem::Marker(MarkerItem::Structural))
                    .expect("Structural");
                let self_ty = tcx.type_of(impl_def_id).instantiate_identity().skip_normalization();
                let rustc_middle::ty::TyKind::Adt(adt, args) = self_ty.kind() else {
                    return err_span_vec(
                        item.span,
                        "`Structural` can only be implemented for struct or enum types",
                    );
                };
                let param_env = tcx.param_env(impl_def_id);
                let typing_env = TypingEnv::non_body_analysis(tcx, impl_def_id);
                for field in adt.all_fields() {
                    let fty =
                        tcx.erase_and_anonymize_regions(field.ty(tcx, args).skip_normalization());
                    let fty = tcx
                        .try_normalize_erasing_regions(
                            typing_env,
                            rustc_middle::ty::Unnormalized::new_wip(fty),
                        )
                        .unwrap_or(fty);
                    // (VIR models `Box<T>`, `Rc<T>` and `Arc<T>` as `T`, and their `PartialEq`
                    // compares the `T`s; `PhantomData`'s are all equal)
                    let mut fty = fty;
                    let mut phantom = false;
                    loop {
                        let rustc_middle::ty::TyKind::Adt(fadt, fargs) = fty.kind() else { break };
                        let did = fadt.did();
                        if Some(did) == tcx.lang_items().phantom_data() {
                            phantom = true;
                            break;
                        }
                        let boxlike = fadt.is_box()
                            || tcx.is_diagnostic_item(rustc_span::sym::Rc, did)
                            || tcx.is_diagnostic_item(rustc_span::sym::Arc, did);
                        if !boxlike {
                            break;
                        }
                        fty = fargs.type_at(0);
                    }
                    if phantom {
                        continue;
                    }
                    // (`Box`, `Rc` and `Arc` inside the field's type are checked by their contents
                    // too, but without rewriting the type: under core's `Option`, `Result`,
                    // tuples, arrays and `&`, whose `PartialEq` compares the components, the walk
                    // goes on; any other type must be `Structural` as it is. An earlier version
                    // rewrote `W<Box<L>>` to `W<L>` before asking, and with a field `x: T::A` of
                    // `W` the two picked different impls of `A`: `ensures false` verified.)
                    fn walk<'tcx>(
                        tcx: rustc_middle::ty::TyCtxt<'tcx>,
                        ty: rustc_middle::ty::Ty<'tcx>,
                        leaf_ok: &dyn Fn(rustc_middle::ty::Ty<'tcx>) -> bool,
                    ) -> bool {
                        use rustc_middle::ty::TyKind;
                        match ty.kind() {
                            TyKind::Adt(a, args)
                                if a.is_box()
                                    || tcx.is_diagnostic_item(rustc_span::sym::Rc, a.did())
                                    || tcx.is_diagnostic_item(rustc_span::sym::Arc, a.did()) =>
                            {
                                walk(tcx, args.type_at(0), leaf_ok)
                            }
                            TyKind::Adt(a, args)
                                if tcx.is_diagnostic_item(rustc_span::sym::Option, a.did())
                                    || tcx.is_diagnostic_item(rustc_span::sym::Result, a.did()) =>
                            {
                                args.types().all(|t| walk(tcx, t, leaf_ok))
                            }
                            TyKind::Tuple(ts) => ts.iter().all(|t| walk(tcx, t, leaf_ok)),
                            TyKind::Array(t, _) => walk(tcx, *t, leaf_ok),
                            TyKind::Ref(_, t, rustc_middle::ty::Mutability::Not) => {
                                walk(tcx, *t, leaf_ok)
                            }
                            _ => leaf_ok(ty),
                        }
                    }
                    let infcx =
                        tcx.infer_ctxt().build(rustc_middle::ty::TypingMode::non_body_analysis());
                    let leaf_ok = |t: rustc_middle::ty::Ty<'tcx>| {
                        infcx
                            .type_implements_trait(structural, [t], param_env)
                            .must_apply_modulo_regions()
                    };
                    let ok = walk(tcx, fty, &leaf_ok);
                    if !ok {
                        return err_span_vec(
                            tcx.def_span(field.did),
                            format!(
                                "`Structural` requires each field to be `Structural` (this one has type `{}`)",
                                fty
                            ),
                        );
                    }
                }
            }
            state.external_info.checked_structural_impls.insert(item.owner_id.to_def_id());
            true
        } else {
            false
        };

        if ignore {
            for impl_item_id in impll.items {
                let def_id = impl_item_id.hir_id().owner.to_def_id();
                no_erasure_needed.push(def_id);
                let assoc_item = ctxt.tcx.associated_item(def_id);
                match assoc_item.kind {
                    AssocKind::Fn { has_self, .. } if has_self => {
                        let impl_item = ctxt.tcx.hir_impl_item(*impl_item_id);
                        if !matches!(&impl_item.kind, ImplItemKind::Fn(_, _)) {
                            panic!("Fn impl item expected");
                        }
                    }
                    _ => {}
                }
            }
            return Ok(());
        } else {
            /* sealed, `unsafe` */
            // Verus attributes are `Unparsed` where get_all_attrs is acceptable per its
            // deprecation message.
            #[allow(deprecated)]
            let trait_attrs = ctxt.tcx.get_all_attrs(trait_def_id);
            let sealed = crate::attributes::is_sealed(
                trait_attrs,
                Some(&mut *ctxt.diagnostics.borrow_mut()),
            )
            .map_err(|e| vec![e])?;

            if sealed {
                return err_span_vec(item.span, "cannot implement `sealed` trait");
            }
        }
    }

    let vattrs = ctxt.get_verifier_attrs(attrs).map_err(|e| vec![e])?;
    let trait_path_typ_args =
        if let Some(TraitImplHeader { trait_ref: TraitRef { path, .. }, .. }) = &impll.of_trait {
            let impl_def_id = item.owner_id.to_def_id();
            state.external_info.internal_trait_impls.insert(impl_def_id);
            let path_span = path.span.to(impll.self_ty.span);
            match trait_impl_to_vir(
                ctxt,
                item.span,
                path_span,
                impl_def_id,
                Some(impll.generics),
                &mut state.external_info,
                module_path.clone(),
                false,
                vattrs.external_trait_blanket,
            )
            .map_err(|e| vec![e])?
            {
                Some((trait_path, types, trait_impl)) => {
                    vir.trait_impls.push(trait_impl);
                    Some((trait_path, types))
                }
                _ => None,
            }
        } else {
            None
        };

    let autoderive_action = if let Some(of_trait) = impll.of_trait
        && is_automatically_derived(attrs)
    {
        let trait_def_id = of_trait.trait_ref.path.res.def_id();
        let rust_item = crate::verus_items::get_rust_item(ctxt.tcx, trait_def_id);
        let action = crate::automatic_derive::get_action(rust_item);
        Some(action)
    } else {
        None
    };

    if vattrs.external_trait_blanket {
        // `verus!` puts this attribute only on the blanket `impl<A: T> TSpec for A` that it makes
        // for `#[verifier::external_trait_extension(TSpec via TSpecImpl)]`; its items are not
        // translated (or verified). A hand-written one on another impl made Verus use that impl's
        // trait specifications without checking its items (`ensures false` verified).
        let is_spec_trait = trait_path_typ_args.as_ref().is_some_and(|(p, _)| {
            state.external_info.external_trait_extension_impl_map.values().any(|spec| spec == p)
        });
        let self_is_param = matches!(
            ctxt.tcx.type_of(impl_def_id).instantiate_identity().skip_normalization().kind(),
            rustc_middle::ty::TyKind::Param(_)
        );
        // (and the spec trait that `verus!` makes has only spec functions; one written by hand
        // with a proof function and this attribute on its blanket impl gave `ensures false`)
        let spec_trait_id = ctxt.tcx.impl_trait_ref(impl_def_id).skip_binder().def_id;
        let items_spec = spec_trait_id.is_local()
            && ctxt.tcx.associated_items(spec_trait_id).in_definition_order().all(|ai| {
                matches!(ai.kind, AssocKind::Fn { .. }) && {
                    let hir_id = ctxt.tcx.local_def_id_to_hir_id(ai.def_id.expect_local());
                    crate::attributes::get_mode(Mode::Exec, ctxt.tcx.hir_attrs(hir_id))
                        == Mode::Spec
                }
            });
        if !(is_spec_trait && self_is_param && items_spec) {
            return err_span_vec(
                item.span,
                "`#[verus::internal(external_trait_blanket)]` is only for the blanket impl that `verus!` makes for `external_trait_extension`",
            );
        }
        for impl_item_id in impll.items {
            let def_id = impl_item_id.hir_id().owner.to_def_id();
            no_erasure_needed.push(def_id);
        }
        return Ok(());
    }

    let mut errors = vec![];
    for impl_item_id in impll.items {
        let r = translate_impl_item(
            ctxt,
            state,
            vir,
            infos,
            item,
            impll,
            &module_path,
            crate_items,
            impl_item_id,
            &trait_path_typ_args,
            impl_def_id,
            &impl_path,
            &autoderive_action,
            no_erasure_needed,
        );
        if let Err(r) = r {
            errors.push(r);
        }
    }
    if errors.len() > 0 { Err(errors) } else { Ok(()) }
}

pub(crate) fn translate_impl_item<'tcx>(
    ctxt: &Context<'tcx>,
    state: &mut State,
    vir: &mut KrateX,
    infos: &mut Vec<FunctionOrConstInfo<'tcx>>,
    item: &'tcx Item<'tcx>,
    impll: &rustc_hir::Impl<'tcx>,
    module_path: &Path,
    crate_items: &CrateItems,
    impl_item_id: &rustc_hir::ImplItemId,
    trait_path_typ_args: &Option<(Path, Typs)>,
    impl_def_id: DefId,
    impl_path: &Path,
    autoderive_action: &Option<crate::automatic_derive::AutomaticDeriveAction>,
    no_erasure_needed: &mut Vec<DefId>,
) -> Result<(), VirErr> {
    let impl_item = ctxt.tcx.hir_impl_item(*impl_item_id);
    let fn_attrs = ctxt.tcx.hir_attrs(impl_item.hir_id());

    if crate_items.is_impl_item_external(*impl_item_id) {
        if trait_path_typ_args.is_some() {
            // sanity check - this should be redundant with prior check in external.rs
            return err_span(
                item.span,
                "an item in a trait impl cannot be marked external - you can either use `external_body`, or mark the entire trait impl as external",
            );
        }
        no_erasure_needed.push(impl_item.owner_id.to_def_id());
        return Ok(());
    }
    let assoc_item = ctxt.tcx.associated_item(impl_item_id.hir_id().owner.to_def_id());
    let mk_trait_function_kind = || -> FunctionKind {
        if let Some((trait_path, trait_typ_args)) = trait_path_typ_args.clone() {
            let ident = impl_item.ident.to_string();
            let ident = vir::ast::Segment::V(Arc::new(ident), 0);
            let path = trait_path.push_segment(ident);
            let fun = FunX { path };
            let method = Arc::new(fun);
            FunctionKind::TraitMethodImpl {
                method,
                impl_path: impl_path.clone(),
                trait_path,
                trait_typ_args,
                inherit_body_from: None,
            }
        } else {
            FunctionKind::Static
        }
    };
    match assoc_item.kind {
        AssocKind::Fn { name: _name, has_self: true | false } => {
            let impl_item_visibility = mk_visibility(&ctxt, impl_item.owner_id.to_def_id());
            match &impl_item.kind {
                ImplItemKind::Fn(sig, body_id) => {
                    let kind = mk_trait_function_kind();
                    if trait_path_typ_args.is_some() {
                        check_impl_fn_where_clauses(
                            ctxt,
                            impl_item.owner_id.to_def_id(),
                            impl_def_id,
                        )?;
                    }

                    check_item_fn(
                        ctxt,
                        state,
                        &mut *infos,
                        Some(&mut vir.reveal_groups),
                        impl_item.owner_id.to_def_id(),
                        kind,
                        impl_item_visibility,
                        &module_path,
                        fn_attrs,
                        crate::rust_to_vir_func::FnOrConstSig::sig(&sig),
                        Some((&impll.generics, impl_def_id)),
                        &impl_item.generics,
                        CheckItemFnEither::BodyId(&body_id),
                        None,
                        None,
                        *autoderive_action,
                        &mut vir.opaque_types,
                        no_erasure_needed,
                    )?;
                }
                _ => unsupported_err!(item.span, "this kind of item in an impl", impl_item_id),
            }
        }
        AssocKind::Type { .. } => {
            if impl_item.generics.predicates.len() != 0
                || impl_item.generics.has_where_clause_predicates
            {
                unsupported_err!(item.span, "generic associated types", impl_item_id);
            }
            if let ImplItemKind::Type(_ty) = impl_item.kind {
                if let Some((trait_path, trait_typ_args)) = trait_path_typ_args.clone() {
                    let name = Arc::new(impl_item.ident.to_string());
                    let assoc_type_impl = translate_assoc_type(
                        ctxt,
                        name,
                        impll.generics.span,
                        Some(&impll.generics),
                        impl_item.span,
                        impl_item.owner_id.to_def_id(),
                        impl_def_id,
                        trait_path,
                        trait_typ_args,
                    )?;
                    vir.assoc_type_impls.push(assoc_type_impl);
                } else {
                    unsupported_err!(item.span, "this kind of item in an impl", impl_item_id);
                }
            } else {
                unsupported_err!(item.span, "this kind of item in an impl", impl_item_id);
            }
        }
        AssocKind::Const { name: _name } => {
            if let ImplItemKind::Const(_ty, ConstItemRhs::Body(body_id)) = &impl_item.kind {
                let def_id = body_id.hir_id.owner.to_def_id();
                let mid_ty = ctxt.tcx.type_of(def_id).skip_binder();
                let vir_ty = ctxt.mid_ty_to_vir(def_id, impl_item.span, &mid_ty, None)?;
                if trait_path_typ_args.is_none() {
                    crate::rust_to_vir_func::check_item_const_or_static(
                        ctxt,
                        state,
                        &mut *infos,
                        impl_item.span,
                        impl_item.owner_id.to_def_id(),
                        mk_visibility(ctxt, impl_item.owner_id.to_def_id()),
                        &module_path,
                        ctxt.tcx.hir_attrs(impl_item.hir_id()),
                        &vir_ty,
                        &body_id,
                        false,
                        Some((&impll.generics, impl_def_id)),
                    )?;
                } else {
                    let kind = mk_trait_function_kind();
                    crate::rust_to_vir_func::check_item_fn(
                        ctxt,
                        state,
                        &mut *infos,
                        Some(&mut vir.reveal_groups),
                        impl_item.owner_id.to_def_id(),
                        kind,
                        mk_visibility(ctxt, impl_item.owner_id.to_def_id()),
                        &module_path,
                        ctxt.tcx.hir_attrs(impl_item.hir_id()),
                        crate::rust_to_vir_func::FnOrConstSig::const_var(impl_item.span, vir_ty),
                        Some((&impll.generics, impl_def_id)),
                        &impl_item.generics,
                        crate::rust_to_vir_func::CheckItemFnEither::BodyId(&body_id),
                        None,
                        None,
                        None,
                        &mut vir.opaque_types,
                        no_erasure_needed,
                    )?;
                }
            } else {
                unsupported_err!(item.span, "this kind of item in an impl", impl_item_id);
            }
        }
    }
    Ok(())
}

pub(crate) fn collect_external_trait_impls<'tcx>(
    ctxt: &Context<'tcx>,
    imported: &Vec<Krate>,
    krate: &mut KrateX,
    external_info: &mut ExternalInfo,
    function_stubs: &Vec<vir::ast::FunctionStub>,
) -> Result<(), VirErr> {
    let tcx = ctxt.tcx;
    let mut considered_impls: HashSet<DefId> = HashSet::new();
    let mut collected_impls: HashSet<DefId> = HashSet::new();

    // All known datatypes:
    for (is_new, k) in
        imported.iter().map(|k| (false, &**k)).chain(vec![(true, &*krate)].into_iter())
    {
        for d in k.datatypes.iter() {
            if let Dt::Path(path) = &d.x.name {
                external_info.type_paths.insert(path.clone(), is_new);
            }
        }
    }

    // Traits declared to Verus (as internal or external) in earlier crates
    let mut old_traits: HashSet<Path> = HashSet::new();
    // Traits declared to Verus (as internal or external) only in current crate
    // (may be current crate's external declaration of trait from another crate)
    let mut new_traits: HashSet<Path> = HashSet::new();

    // First, collect all traits known to Verus:
    for t in imported.iter().flat_map(|k| k.traits.iter()) {
        old_traits.insert(t.x.name.clone());
    }
    for t in krate.traits.iter() {
        if !old_traits.contains(&t.x.name) {
            new_traits.insert(t.x.name.clone());
        }
    }
    let mut all_traits = old_traits;
    all_traits.extend(new_traits.iter().cloned());
    let mut all_trait_ids: Vec<DefId> = Vec::new();
    for c in tcx.crates(()) {
        assert!(*c != rustc_span::def_id::LOCAL_CRATE);
        for trait_id in tcx.traits(*c) {
            let path = def_id_to_vir_path_option(tcx, &ctxt.verus_items, *trait_id);
            if let Some(path) = path {
                if all_traits.contains(&path) {
                    all_trait_ids.push(*trait_id);
                }
            }
        }
    }
    // LOCAL_CRATE traits are separate:
    all_trait_ids.extend(external_info.local_trait_ids.iter().cloned());
    external_info.trait_id_set.extend(all_trait_ids.iter().cloned());

    let mut trait_map: HashMap<Path, Vec<Trait>> =
        krate.traits.iter().map(|t| (t.x.name.clone(), vec![t.clone()])).collect();
    for k in imported {
        for t in k.traits.iter() {
            trait_map.entry(t.x.name.clone()).or_default().push(t.clone());
        }
    }

    // (the modes of the trait methods, for `--no-cheating`; this crate's functions are only
    // stubs at this point)
    let method_modes: HashMap<Fun, Mode> = function_stubs
        .iter()
        .map(|f| (f.x.name.clone(), f.x.mode))
        .chain(
            imported.iter().flat_map(|k| k.functions.iter()).map(|f| (f.x.name.clone(), f.x.mode)),
        )
        .collect();

    // `Structural` makes exec `==` SMT equality. Verus checks an impl of it inside `verus!` (a
    // derived `PartialEq`, no ghost fields), but not one outside, which is trusted then: with a
    // hand-written `eq` that returns `false`, `ensures false` verified. `--no-cheating` rejects it.
    if ctxt.cmd_line_args.no_cheating {
        if let Some(structural) =
            ctxt.verus_items.name_to_id.get(&VerusItem::Marker(MarkerItem::Structural))
        {
            for impl_def_id in tcx.all_impls(*structural) {
                if impl_def_id.is_local()
                    && !external_info.internal_trait_impls.contains(&impl_def_id)
                    && !external_info.checked_structural_impls.contains(&impl_def_id)
                {
                    return Err(vir::messages::error(
                        &ctxt.spans.to_air_span(tcx.def_span(impl_def_id)),
                        "with --no-cheating, an impl of `Structural` must be inside `verus!`, which checks it",
                    ));
                }
            }
        }
    }

    // (the impls that other crates verified)
    let verified_impls: HashSet<Path> = imported
        .iter()
        .flat_map(|k| k.trait_impls.iter())
        .filter(|i| !i.x.auto_imported)
        .map(|i| i.x.impl_path.clone())
        .collect();

    // Next, collect all possible new implementations of traits known to Verus:
    let mut auto_import_impls: Vec<DefId> = Vec::new();
    for trait_id in all_trait_ids {
        let path = ctxt.def_id_to_vir_path(trait_id);
        for impl_def_id in tcx.all_impls(trait_id) {
            if considered_impls.contains(&impl_def_id) {
                continue;
            }
            considered_impls.insert(impl_def_id);
            if external_info.internal_trait_impls.contains(&impl_def_id) {
                // already processed our own trait impls
                continue;
            }
            // An impl that Verus does not verify (outside `verus!`, `#[verifier::external]`, or in
            // a crate that Verus does not verify) of a trait that Verus verifies: calls through
            // the trait use the specifications of the trait's proof and exec functions for it,
            // without checking them (with `fn lem() ensures false;`, `ensures false` verified).
            // That is a trusted assumption, which `--no-cheating` does not allow. (Checked before
            // the filters below, which may leave the impl out of VIR: the trait's specifications
            // are used for it all the same.)
            // (Only the proof and exec functions, and the consts, that the impl defines itself:
            // the trait's default bodies were verified for every type. A const's value is used
            // by verified code, e.g. assumed to satisfy its type's invariant.)
            if ctxt.cmd_line_args.no_cheating
                && tcx.impl_polarity(impl_def_id) == rustc_middle::ty::ImplPolarity::Positive
                && !verified_impls.contains(&ctxt.def_id_to_vir_path(impl_def_id))
                && trait_map.get(&path).is_some_and(|ts| ts.iter().any(|t| t.x.proxy.is_none()))
                && tcx.associated_items(impl_def_id).in_definition_order().any(|item| {
                    match item.kind {
                        rustc_middle::ty::AssocKind::Const { .. } => true,
                        rustc_middle::ty::AssocKind::Fn { .. } => {
                            item.trait_item_def_id().is_some_and(|tid| {
                                let fun = Arc::new(FunX { path: ctxt.def_id_to_vir_path(tid) });
                                method_modes.get(&fun).is_some_and(|mode| *mode != Mode::Spec)
                            })
                        }
                        // (an associated type with a trait bound passes on the dictionary of
                        // its value, which Verus cannot follow in an impl it does not see:
                        // `type A = V<W<D>> where V<W<D>>: Tr` hid a cycle)
                        rustc_middle::ty::AssocKind::Type { .. } => {
                            item.trait_item_def_id().is_some_and(|tid| {
                                let li = tcx.lang_items();
                                tcx.item_bounds(tid).skip_binder().iter().any(|c| {
                                    match c.kind().skip_binder() {
                                        rustc_middle::ty::ClauseKind::Trait(tp) => ![
                                            li.sized_trait(),
                                            li.meta_sized_trait(),
                                            li.pointee_sized_trait(),
                                        ]
                                        .contains(&Some(tp.def_id())),
                                        rustc_middle::ty::ClauseKind::Projection(_) => true,
                                        _ => false,
                                    }
                                })
                            })
                        }
                    }
                })
            {
                return Err(vir::messages::error(
                    &ctxt.spans.to_air_span(tcx.def_span(impl_def_id)),
                    format!(
                        "with --no-cheating, an impl of `{}`, a trait that Verus verifies, must be verified: Verus would use the trait's specifications for it without checking them",
                        vir::ast_util::path_as_friendly_rust_name(&path)
                    ),
                )
                .help("write the impl inside `verus!` (and without `#[verifier::external]`)"));
            }
            let is_new_trait = new_traits.contains(&path);
            let is_local_impl = impl_def_id.krate == rustc_span::def_id::LOCAL_CRATE;
            let mut has_new_types = false;
            for arg in tcx.impl_trait_ref(impl_def_id).skip_binder().args.iter() {
                for arg in arg.walk() {
                    if let Some(ty) = arg.as_type() {
                        use rustc_middle::ty::TyKind;
                        if let TyKind::Adt(rustc_middle::ty::AdtDef(adt_def_data), _) = ty.kind() {
                            if external_info.has_type_id(ctxt, adt_def_data.did) == Some(true) {
                                has_new_types = true;
                            }
                        }
                    }
                }
            }
            if is_new_trait || is_local_impl || has_new_types {
                // Either the trait is new to us, or the impl is new to us
                auto_import_impls.push(impl_def_id);
            }
        }
    }

    // Process only the new implementations that could be visible to Verus:
    'impls: for impl_def_id in auto_import_impls {
        let trait_ref = tcx.impl_trait_ref(impl_def_id);
        for arg in trait_ref.skip_binder().args.iter() {
            if !crate::rust_to_vir_base::mid_arg_filter_for_external_impls(
                ctxt,
                arg.walk(),
                external_info,
            ) {
                continue 'impls;
            }
        }
        if !crate::rust_to_vir_base::mid_generics_filter_for_external_impls(
            ctxt,
            impl_def_id,
            external_info,
        ) {
            continue;
        }
        let span = tcx.def_span(impl_def_id);
        // (only the cycle error: other errors drop the impl from the model, as they did)
        if impl_def_id.is_local() {
            if let Err(e) = impl_dependency_paths(ctxt, impl_def_id, span) {
                if e.note == SELF_CYCLE_ERR {
                    return Err(e);
                }
            }
        }
        let impl_path = ctxt.def_id_to_vir_path(impl_def_id);
        let module_path = impl_path.pop_segment();
        let t_impl_opt = trait_impl_to_vir(
            ctxt,
            span,
            span,
            impl_def_id,
            None,
            external_info,
            module_path,
            true,
            false,
        );
        if let Ok(Some((trait_path, trait_typ_args, trait_impl))) = t_impl_opt {
            let mut assoc_type_impls: Vec<AssocTypeImpl> = Vec::new();
            for assoc_item in tcx.associated_items(impl_def_id).in_definition_order() {
                match assoc_item.kind {
                    rustc_middle::ty::AssocKind::Type { .. } => {
                        let name = Arc::new(assoc_item.ident(tcx).to_string());
                        if !trait_map[&trait_path].iter().any(|t| t.x.assoc_typs.contains(&name)) {
                            continue;
                        }
                        // (`!` is not auto-imported in an impl's trait arguments, where
                        // `impl<T> From<!> for T` would conflict with `impl<T> From<T> for T`;
                        // as the value of an associated type it is fine, and needed since Rust
                        // 1.100 made `Infallible` an alias of `!`, e.g. the `Error` of the
                        // blanket `impl<T, U: Into<T>> TryFrom<U> for T`)
                        let assoc_ty = tcx.type_of(assoc_item.def_id).skip_binder();
                        if !assoc_ty.is_never()
                            && !crate::rust_to_vir_base::mid_ty_filter_for_external_impls(
                                ctxt,
                                &assoc_ty,
                                external_info,
                            )
                        {
                            continue 'impls;
                        }
                        match translate_assoc_type(
                            ctxt,
                            name,
                            span,
                            None,
                            span,
                            assoc_item.def_id,
                            impl_def_id,
                            trait_path.clone(),
                            trait_typ_args.clone(),
                        ) {
                            Ok(assoc_type_impl) => {
                                assoc_type_impls.push(assoc_type_impl);
                            }
                            _ => {
                                continue 'impls;
                            }
                        }
                    }
                    _ => {}
                }
            }
            // An impl with bounds that Verus leaves out would apply to more types in the model
            // than in Rust: the model does not get it, only the trait-conflict check does
            // (also where-clauses on its associated types, e.g. `type X = .. where Self: Send`,
            // which VIR does not have)
            // (any clause but an outlives one: VIR has none of them, and a trait bound there
            // can hide a dependency, as `type A = V<W<D>> where V<W<D>>: Tr` hid a cycle)
            let assoc_where = tcx.associated_items(impl_def_id).in_definition_order().any(|item| {
                matches!(item.kind, rustc_middle::ty::AssocKind::Type { .. })
                    && tcx.clauses_of(item.def_id).clauses.iter().any(|(c, _)| {
                        let li = tcx.lang_items();
                        match c.kind().skip_binder() {
                            rustc_middle::ty::ClauseKind::RegionOutlives(_)
                            | rustc_middle::ty::ClauseKind::TypeOutlives(_) => false,
                            rustc_middle::ty::ClauseKind::Trait(tp) => {
                                ![li.sized_trait(), li.meta_sized_trait(), li.pointee_sized_trait()]
                                    .contains(&Some(tp.def_id()))
                            }
                            _ => true,
                        }
                    })
            });
            let modeled = !crate::rust_to_vir_func::has_auto_trait_bounds(tcx, impl_def_id)
                && !assoc_where
                && higher_ranked_in_trait_impl(
                    tcx,
                    impl_def_id,
                    allow_fn_bounds(ctxt, impl_def_id),
                )
                .is_none();
            if modeled {
                krate.trait_impls.push(trait_impl);
                krate.assoc_type_impls.append(&mut assoc_type_impls);
            } else {
                krate.conflict_only_trait_impls.push(trait_impl);
                krate.conflict_only_assoc_type_impls.append(&mut assoc_type_impls);
            }
            collected_impls.insert(impl_def_id);
        } else if let Ok(None) = t_impl_opt {
            // Negative impl; do nothing for now
        } else {
            // Ideally, our filtering should prevent us from reaching here.
            // Probably, we didn't want to include the external impl anyway,
            // so drop it rather than failing.
            // TODO: add a mode for rust_verify_test that fails if this is reached.
        }
    }

    let mut func_map = HashMap::<Fun, vir::ast::FunctionStub>::new();
    for function in function_stubs.iter() {
        func_map.insert(function.x.name.clone(), function.clone());
    }
    let mut trait_map = HashMap::<Path, Trait>::new();
    for traitt in krate.traits.iter() {
        trait_map.insert(traitt.x.name.clone(), traitt.clone());
    }

    let mut new_trait_impls = IndexMap::<Path, (DefId, Vec<(DefId, rustc_span::Span)>)>::new();

    for (def_id, span) in external_info.external_fn_specification_trait_method_impls.iter() {
        let trait_method_impl = ctxt.def_id_to_vir_path(*def_id);
        let trait_impl = trait_method_impl.pop_segment();
        match new_trait_impls.get_mut(&trait_impl) {
            Some(m) => {
                m.1.push((*def_id, *span));
            }
            None => {
                let impl_def_id = tcx.impl_of_assoc(*def_id).unwrap();
                new_trait_impls.insert(trait_impl, (impl_def_id, vec![(*def_id, *span)]));
            }
        }
    }

    for (impl_path, (impl_def_id, funs)) in new_trait_impls.iter() {
        let trait_ref = tcx.impl_trait_ref(*impl_def_id);
        let trait_did = trait_ref.skip_binder().def_id;
        let trait_path = ctxt.def_id_to_vir_path(trait_did);
        let Some(traitt) = trait_map.get(&trait_path) else {
            continue;
        };

        let span = funs[0].1;

        let mut methods_we_have = IndexSet::<vir::ast::Segment>::new();
        for (fun_def_id, fun_span) in funs.iter() {
            let path = ctxt.def_id_to_vir_path(*fun_def_id);
            if !methods_we_have.insert(path.last_segment()) {
                return err_span(*fun_span, "duplicate `assume_specification` for this method");
            }
        }

        // Methods for which the trait itself supplies a body don't need their own
        // assume_specification: calls to them are redirected to the trait declaration's spec.
        let trait_provided_methods: IndexSet<String> = tcx
            .associated_items(trait_did)
            .in_definition_order()
            .filter(|assoc_item| {
                matches!(assoc_item.kind, AssocKind::Fn { .. })
                    && assoc_item.defaultness(tcx).has_value()
            })
            .map(|assoc_item| assoc_item.ident(tcx).to_string())
            .collect();

        for method in traitt.x.methods.iter() {
            let f = &func_map[method];
            if matches!(&f.x.kind, FunctionKind::TraitMethodDecl { has_default: true, .. }) {
                continue;
            }
            let method_name = method.path.last_segment();
            if method_name.name().is_some_and(|name| trait_provided_methods.contains(&**name)) {
                continue;
            }
            if !methods_we_have.contains(&method_name) {
                return err_span(
                    span,
                    format!(
                        "using `assume_specification` for this function requires you to specify all other functions for the same trait impl, but the method `{:}` is missing",
                        method.path.last_segment()
                    ),
                );
            }
        }

        if collected_impls.contains(impl_def_id) {
            continue;
        }

        let module_path = impl_path.pop_segment();

        if let Some((_trait_path, _types, trait_impl)) = trait_impl_to_vir(
            ctxt,
            span,
            span,
            *impl_def_id,
            None,
            external_info,
            module_path,
            false,
            false,
        )? {
            krate.trait_impls.push(trait_impl);
        }
    }

    Ok(())
}

/// VIR has no higher-ranked binders: `for<'a> C: Tr<'a>` becomes `C: Tr`, and
/// `dyn for<'a> Tr<&'a u8>` is the same type as `dyn Tr<&'static u8>`
/// (`rust_to_vir_base::check_generic_bound`, `mid_ty_to_vir`). A trait impl with such a binder in
/// its header or its bounds would apply to more types in the model than in Rust. Two impls that
/// rustc keeps apart only by the binder would then overlap in the model, and the trait-conflict
/// check, which sees only the impls in VIR, can miss it: `ensures false` verified with
/// `impl<C> T for W<C> where for<'a> C: Tr<'a>` and `impl T for W<M>`, `M` having only
/// `Tr<'static>`, and with `Box<dyn for<'a> Tr<&'a u8>>` and `Box<dyn Tr<&'static u8>>` in two
/// impl headers. So such an impl is rejected, or not imported (like an impl with a bound on
/// `Send`, `rust_to_vir_base::is_unmodeled_auto_trait`). A binder whose variables are not used
/// does not count. Neither do the bounds of functions, which only weaken what a function assumes.
///
/// Exception (`allow_fn_bounds`, for std's impls and vstd's own): a bound on `FnOnce`, `FnMut` or
/// `Fn` (or on `FnOnce::Output`) whose binder is that of its argument types, as in
/// `impl<I: Iterator, P> Iterator for Filter<I, P> where P: FnMut(&I::Item) -> bool` (and vstd's
/// `IteratorSpecImpl` for `Filter`). The model takes it as `P: FnMut(&I::Item)` for one lifetime,
/// so it applies also when `P` is `spec_fn(&'static u8) -> bool`. A user's impl that overlapped
/// such an impl in the model would need rustc to decide `Filter<..>: Iterator`, which coherence
/// does not decide for a trait and a type that are both foreign to the user's crate (and not
/// `#[fundamental]`): rustc reports such an overlap itself (E0119). A user's impl with such a
/// bound is rejected like any other: `Fn` traits are `#[fundamental]`, so with
/// `impl<C: Fn(&u8) -> bool> T for W<C>`, `impl T for W<spec_fn(&'static u8) -> bool>` and a
/// function `g<D: Fn(&'static u8) -> bool>` called with that `spec_fn` type, `ensures false`
/// verified (and a fixed lifetime can hide behind a projection or a type parameter).
pub(crate) fn higher_ranked_in_trait_impl<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    impl_def_id: DefId,
    allow_fn_bounds: bool,
) -> Option<&'static str> {
    use rustc_middle::ty::{ClauseKind, TypeVisitableExt, Unnormalized};
    let env = TypingEnv::post_analysis(tcx, impl_def_id);
    let trait_ref = tcx.impl_trait_ref(impl_def_id).instantiate_identity().skip_normalization();
    let trait_ref = tcx
        .try_normalize_erasing_regions(env, Unnormalized::new_wip(trait_ref))
        .unwrap_or(trait_ref);
    if trait_ref.args.iter().any(|a| a.has_bound_vars()) {
        return Some("a type with a higher-ranked lifetime (`for<'a> ..`) in its header");
    }
    let fn_traits = [
        tcx.lang_items().fn_once_trait(),
        tcx.lang_items().fn_mut_trait(),
        tcx.lang_items().fn_trait(),
    ];
    for (clause, _span) in tcx.clauses_of(impl_def_id).clauses.iter() {
        let clause = tcx
            .try_normalize_erasing_regions(env, Unnormalized::new_wip(*clause))
            .unwrap_or(*clause);
        let kind = clause.kind();
        let outer_used = kind.skip_binder().has_escaping_bound_vars();
        let nested = tcx.instantiate_bound_regions_with_erased(kind).has_bound_vars();
        if nested {
            return Some("a type with a higher-ranked lifetime (`for<'a> ..`) in its bounds");
        }
        if !outer_used {
            continue;
        }
        let is_fn_bound = match kind.skip_binder() {
            ClauseKind::Trait(t) => fn_traits.contains(&Some(t.def_id())),
            ClauseKind::Projection(p) => {
                Some(p.projection_term.trait_def_id(tcx)) == tcx.lang_items().fn_once_trait()
            }
            _ => false,
        };
        if !(is_fn_bound && allow_fn_bounds) {
            return Some("a higher-ranked bound (`for<'a> ..`)");
        }
    }
    None
}

/// std's impls and vstd's own may have a higher-ranked bound on `Fn` (`higher_ranked_in_trait_impl`).
/// The std crates are found by their lang items and diagnostic items, not by name: a user's crate
/// may be named `std`.
pub(crate) fn allow_fn_bounds<'tcx>(ctxt: &Context<'tcx>, def_id: DefId) -> bool {
    let tcx = ctxt.tcx;
    if def_id.is_local() {
        // (`--is-vstd` and `--is-core` are trusted flags, which `--no-cheating` rejects)
        return matches!(
            ctxt.cmd_line_args.vstd,
            crate::config::Vstd::IsVstd | crate::config::Vstd::IsCore
        );
    }
    let std_crates = [
        tcx.lang_items().sized_trait(),
        tcx.lang_items().owned_box(),
        tcx.get_diagnostic_item(rustc_span::sym::HashMap),
    ];
    std_crates.iter().flatten().any(|d| d.krate == def_id.krate)
}

/// Does `def_id` (or its parent impl or trait) have a clause that uses a higher-ranked binder
/// (`for<'a> ..`, including the one of an elided lifetime in `F: Fn(&u8)`)?
pub(crate) fn has_higher_ranked_clauses<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: DefId,
) -> bool {
    use rustc_middle::ty::TypeVisitableExt;
    let mut cur = Some(def_id);
    while let Some(d) = cur {
        let preds = tcx.clauses_of(d);
        if preds.clauses.iter().any(|(clause, _)| {
            let kind = clause.kind();
            kind.skip_binder().has_escaping_bound_vars()
                || tcx.instantiate_bound_regions_with_erased(kind).has_bound_vars()
        }) {
            return true;
        }
        cur = preds.parent;
    }
    false
}

/// Does `def_id` itself (not its parents) have a where-clause that VIR leaves out and that could
/// matter: a bound on `Send`, `Sync` or `Unpin`, or one with a higher-ranked binder? (Outlives
/// clauses such as `where Self: 'a` do not: VIR has no lifetimes, and rustc's coherence works up
/// to them.)
pub(crate) fn has_unmodeled_clause<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: DefId,
) -> bool {
    use rustc_middle::ty::{ClauseKind, TypeVisitableExt};
    tcx.clauses_of(def_id).clauses.iter().any(|(clause, _)| {
        let kind = clause.kind();
        let auto = match kind.skip_binder() {
            ClauseKind::Trait(t) => {
                crate::rust_to_vir_base::is_unmodeled_auto_trait(tcx, t.def_id())
            }
            _ => false,
        };
        auto || kind.skip_binder().has_escaping_bound_vars()
            || tcx.instantiate_bound_regions_with_erased(kind).has_bound_vars()
    })
}

/// With `#[verifier::external_trait_extension(TSpec via TSpecImpl)]` (vstd's `IteratorSpec`,
/// `PartialEqSpecImpl`, ..), an `impl TSpecImpl for S` gives the spec functions that the
/// specifications of `T`'s methods use for `S`, and it is merged into `impl T for S`. When that
/// impl is one that Verus does not verify (outside `verus!`, or derived, as `#[derive(PartialEq)]`
/// is), Verus uses `T`'s specifications for its methods with spec functions of the user's choice,
/// without checking them (`eq_spec` false for a derived `eq` that returns `true` gave
/// `ensures false`). That is a trusted assumption, which `--no-cheating` does not allow, except
/// for what `#[derive(StructuralEq)]` makes (`derived_structural_eq_spec`).
pub(crate) fn check_extension_impls_verified<'tcx>(
    ctxt: &Context<'tcx>,
    imported: &Vec<Krate>,
    krate: &KrateX,
    external_info: &ExternalInfo,
) -> Result<(), VirErr> {
    if !ctxt.cmd_line_args.no_cheating {
        return Ok(());
    }
    let mut spec_to_trait: HashMap<&Path, &Path> = HashMap::new();
    for t in krate.traits.iter().chain(imported.iter().flat_map(|k| k.traits.iter())) {
        if let Some((spec, _)) = &t.x.external_trait_extension {
            spec_to_trait.insert(spec, &t.x.name);
        }
    }
    let by_path: HashMap<&Path, &TraitImpl> =
        krate.trait_impls.iter().map(|i| (&i.x.impl_path, i)).collect();
    let internal: HashMap<Path, DefId> = external_info
        .internal_trait_impls
        .iter()
        .map(|d| (ctxt.def_id_to_vir_path(*d), *d))
        .collect();
    for i in krate.trait_impls.iter() {
        if i.x.auto_imported || i.x.external_trait_blanket {
            continue;
        }
        let Some(t) = spec_to_trait.get(&i.x.trait_path) else { continue };
        for ip in i.x.trait_typ_arg_impls.x.iter() {
            let vir::ast::ImplPath::TraitImplPath(p) = ip else { continue };
            let Some(origin) = by_path.get(p) else { continue };
            if &origin.x.trait_path != *t || !origin.x.auto_imported {
                continue;
            }
            if internal
                .get(&i.x.impl_path)
                .is_some_and(|d| derived_structural_eq_spec(ctxt, *d, external_info))
            {
                continue;
            }
            return Err(vir::messages::error(
                &i.span,
                format!(
                    "with --no-cheating, this specification is for an impl of `{}` that Verus does not verify (outside `verus!`, or derived): Verus would use the trait's specifications for it without checking them",
                    vir::ast_util::path_as_friendly_rust_name(t)
                ),
            )
            .secondary_label(&origin.span, "the impl that Verus does not verify"));
        }
    }
    Ok(())
}

/// A `PartialEqSpecImpl` impl with the shape that `#[derive(StructuralEq)]` makes:
/// `obeys_eq_spec` is `true` and `eq_spec` is `spec_eq(self, other)` (hand-written the same way is
/// fine too), for a type that is `Structural` in the spec impl's environment, with a
/// `Structural` impl that Verus checked (so its `PartialEq` is the built-in derived one, which is
/// exactly that equality).
fn derived_structural_eq_spec<'tcx>(
    ctxt: &Context<'tcx>,
    ext: DefId,
    external_info: &ExternalInfo,
) -> bool {
    use rustc_hir::{ExprKind, Node, QPath, def::Res};
    let tcx = ctxt.tcx;
    if !ext.is_local() {
        return false;
    }

    let adt_of = |d: DefId| match tcx.type_of(d).instantiate_identity().skip_normalization().kind()
    {
        rustc_middle::ty::TyKind::Adt(a, _) => Some(a.did()),
        _ => None,
    };
    let Some(adt) = adt_of(ext) else { return false };
    // (the spec impl's own type must be `Structural` in its environment, so that its
    // `PartialEq` is the derived one, which is exactly `spec_eq`: a generic spec impl over a type
    // with a field that is not `Structural`, or one for an instance with a hand-written
    // `PartialEq`, is not)
    {
        use crate::rustc_trait_selection::infer::InferCtxtExt;
        use crate::rustc_trait_selection::infer::TyCtxtInferExt;
        let Some(structural) =
            ctxt.verus_items.name_to_id.get(&VerusItem::Marker(MarkerItem::Structural))
        else {
            return false;
        };
        let self_ty = tcx.type_of(ext).instantiate_identity().skip_normalization();
        // (`spec_eq(self, other)` is the derived `eq` only for `Rhs = Self`: with
        // `impl PartialEqSpecImpl<&S> for S` next to a hand-written `impl PartialEq<&S> for S`,
        // `spec_eq` sees through the reference while the compiled `eq` is the hand-written one)
        let rhs =
            tcx.impl_trait_ref(ext).instantiate_identity().skip_normalization().args.type_at(1);
        if rhs != self_ty {
            return false;
        }
        let infcx = tcx.infer_ctxt().build(rustc_middle::ty::TypingMode::non_body_analysis());
        if !infcx
            .type_implements_trait(*structural, [self_ty], tcx.param_env(ext))
            .must_apply_modulo_regions()
        {
            return false;
        }
    }
    if !external_info.checked_structural_impls.iter().any(|s| adt_of(*s) == Some(adt)) {
        return false;
    }
    let peel = |body: &'tcx rustc_hir::Body<'tcx>| -> &'tcx rustc_hir::Expr<'tcx> {
        match &body.value.kind {
            ExprKind::Block(b, _) if b.stmts.is_empty() && b.expr.is_some() => b.expr.unwrap(),
            _ => body.value,
        }
    };
    let (mut obeys_ok, mut eq_ok) = (false, false);
    for item in tcx.associated_items(ext).in_definition_order() {
        let Some(item_local) = item.def_id.as_local() else { return false };
        let Node::ImplItem(ii) = tcx.hir_node_by_def_id(item_local) else { return false };
        let rustc_hir::ImplItemKind::Fn(_, body_id) = ii.kind else { return false };
        let body = tcx.hir_body(body_id);
        let e = peel(body);
        match item.ident(tcx).as_str() {
            "obeys_eq_spec" => {
                obeys_ok = matches!(&e.kind, ExprKind::Lit(lit)
                    if matches!(lit.node, rustc_ast::LitKind::Bool(true)));
            }
            "eq_spec" => {
                let param = |k: usize, a: &rustc_hir::Expr<'tcx>| match &a.kind {
                    ExprKind::Path(QPath::Resolved(None, path)) => {
                        matches!(path.res, Res::Local(h) if body.params.get(k).is_some_and(|p| p.pat.hir_id == h))
                    }
                    _ => false,
                };
                eq_ok = match &e.kind {
                    ExprKind::Call(f, args) if args.len() == 2 => {
                        let is_spec_eq = match &f.kind {
                            ExprKind::Path(QPath::Resolved(None, path)) => {
                                path.res.opt_def_id().is_some_and(|d| {
                                    matches!(
                                        ctxt.verus_items.id_to_name.get(&d),
                                        Some(VerusItem::BinaryOp(
                                            verus_items::BinaryOpItem::Equality(
                                                verus_items::EqualityItem::SpecEq
                                            )
                                        ))
                                    )
                                })
                            }
                            _ => false,
                        };
                        is_spec_eq && param(0, &args[0]) && param(1, &args[1])
                    }
                    _ => false,
                };
            }
            _ => return false,
        }
    }
    obeys_ok && eq_ok
}

/// The impls that a trait impl depends on, for the supertraits of its trait and the bounds on the
/// trait's parameters (`TraitImplX::trait_typ_arg_impls`), including the impl itself (for the
/// trait's own `Self: Trait`), which `recursive_types` leaves out.
///
/// The impl may also come back *through another impl*: with `trait Sub: Tr`,
/// `impl<C: Sub> Tr for C` and `impl Sub for W`, the supertrait `W: Tr` of `impl Sub for W` is
/// the blanket impl, whose bound `W: Sub` is `impl Sub for W` again. Rust allows it (an impl's
/// supertraits are checked only where it is defined), but the dictionaries are then cyclic, and
/// the methods of the blanket impl, which get `C: Tr` from `C: Sub`, could call themselves without
/// an edge in the call graph (`ensures false` verified). `recursive_types` dropped that edge, as
/// it does the direct one, so it is an error here.
const SELF_CYCLE_ERR: &str = "Verus does not support a trait impl whose supertraits are satisfied through the impl itself (by way of another impl's bounds): it could hide recursion";

pub(crate) fn impl_dependency_paths<'tcx>(
    ctxt: &Context<'tcx>,
    impl_def_id: DefId,
    span: Span,
) -> Result<vir::ast::ImplPaths, VirErr> {
    let trait_ref = ctxt.tcx.impl_trait_ref(impl_def_id);
    let trait_did = trait_ref.skip_binder().def_id;
    let mut direct_self = None;
    let impl_paths = crate::rust_to_vir_base::get_impl_paths(
        ctxt.tcx,
        &ctxt.verus_items,
        impl_def_id,
        trait_did,
        trait_ref.skip_binder().args,
        Some((trait_did, &mut direct_self)),
        span,
    )?;
    let own = vir::ast::ImplPath::TraitImplPath(ctxt.def_id_to_vir_path(impl_def_id));
    if impl_paths.contains(&own) {
        return Err(vir::messages::error(&ctxt.spans.to_air_span(ctxt.tcx.def_span(impl_def_id)), SELF_CYCLE_ERR)
        .help("this happens with `trait Sub: Tr`, `impl<C: Sub> Tr for C` and `impl Sub for W`; implement `Tr` for `W` directly instead"));
    }
    let mut impl_paths = (*impl_paths).clone();
    if let Some(p) = direct_self {
        impl_paths.push(p);
    }
    Ok(Arc::new(impl_paths))
}

/// Each proof or exec function that a trait impl of this crate defines in Rust must be in VIR as
/// that impl's function, when Verus verifies the impl (it is not auto-imported): calls through the
/// trait use the trait's specification for it. An impl item could be left out of VIR or turned
/// into something else (a `broadcast group` named like the method, a hand-written
/// `#[verus::internal(reveal_group)]`), and then that specification was used for code that was
/// not checked against it (`ensures false` verified). `--no-cheating` does not allow that.
/// (Functions that the impl does not define come from the trait's default body: verified for a
/// trait that Verus verifies, trusted as other std code for a std trait's.)
pub(crate) fn check_trait_impls_complete<'tcx>(
    ctxt: &Context<'tcx>,
    krate: &Krate,
    other_crates: &[Krate],
) -> Result<(), VirErr> {
    if !ctxt.cmd_line_args.no_cheating {
        return Ok(());
    }
    let tcx = ctxt.tcx;
    let mut decl_modes: HashMap<&Fun, Mode> = HashMap::new();
    for f in krate.functions.iter().chain(other_crates.iter().flat_map(|k| k.functions.iter())) {
        if let FunctionKind::TraitMethodDecl { .. } = &f.x.kind {
            decl_modes.insert(&f.x.name, f.x.mode);
        }
    }
    let mut defined: HashSet<(&Path, &Fun)> = HashSet::new();
    for f in krate.functions.iter() {
        if let FunctionKind::TraitMethodImpl { method, impl_path, .. } = &f.x.kind {
            defined.insert((impl_path, method));
        }
    }
    let verified: HashSet<&Path> = krate
        .trait_impls
        .iter()
        .filter(|i| !i.x.auto_imported && !i.x.external_trait_blanket)
        .map(|i| &i.x.impl_path)
        .collect();
    for (_, impls) in tcx.all_local_trait_impls(()).iter() {
        for impl_local in impls {
            let impl_def_id = impl_local.to_def_id();
            let impl_path = ctxt.def_id_to_vir_path(impl_def_id);
            if !verified.contains(&impl_path) {
                continue;
            }
            for item in tcx.associated_items(impl_def_id).in_definition_order() {
                if !matches!(item.kind, rustc_middle::ty::AssocKind::Fn { .. }) {
                    continue;
                }
                let Some(tid) = item.trait_item_def_id() else { continue };
                let method = Arc::new(FunX { path: ctxt.def_id_to_vir_path(tid) });
                let Some(mode) = decl_modes.get(&method) else { continue };
                if *mode != Mode::Spec && !defined.contains(&(&impl_path, &method)) {
                    return Err(vir::messages::error(
                        &ctxt.spans.to_air_span(tcx.def_span(item.def_id)),
                        format!(
                            "with --no-cheating, `{}` must be a function that Verus verifies: calls through the trait would use its specification without checking it",
                            item.ident(tcx)
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// A trait method implementation cannot have a trait (or projection) where-clause that the
/// trait's declaration of the method does not have, as it cannot have `requires` of its own. Rust
/// allows one that the impl entails (`proof fn lem<E>() where W<E>: Tr` in `impl<C> Tr for W<C>`),
/// and then the method builds that dictionary itself from the impl, while rustc reports the bound
/// as satisfied by the where-clause: the call graph had no edge for it, and recursion through it
/// was not seen (`ensures false` verified).
fn check_impl_fn_where_clauses<'tcx>(
    ctxt: &Context<'tcx>,
    impl_fn: DefId,
    impl_def_id: DefId,
) -> Result<(), VirErr> {
    use rustc_middle::ty::ClauseKind;
    let tcx = ctxt.tcx;
    let Some(trait_fn) = tcx.associated_item(impl_fn).trait_item_def_id() else { return Ok(()) };
    let impl_trait_args = tcx.impl_trait_ref(impl_def_id).skip_binder().args;
    let trait_args = rustc_middle::ty::GenericArgs::identity_for_item(tcx, impl_fn).rebase_onto(
        tcx,
        impl_def_id,
        impl_trait_args,
    );
    // (compared normalized and erased; the declaration's clauses with what they imply, and the
    // impl's own where-clauses, are fine: their dictionaries come from the caller, or from
    // wherever the impl is selected, which has the edges)
    let env = TypingEnv::non_body_analysis(tcx, impl_fn);
    let norm = |c: rustc_middle::ty::Clause<'tcx>| {
        let c = tcx.erase_and_anonymize_regions(c);
        tcx.try_normalize_erasing_regions(env, rustc_middle::ty::Unnormalized::new_wip(c))
            .unwrap_or(c)
    };
    let decl_clauses: Vec<rustc_middle::ty::Clause<'tcx>> = tcx
        .clauses_of(trait_fn)
        .instantiate_own(tcx, trait_args)
        .map(|(c, _)| c.skip_norm_wip())
        .collect();
    let mut allowed: Vec<rustc_middle::ty::Clause<'tcx>> =
        rustc_infer::traits::util::elaborate(tcx, decl_clauses).map(norm).collect();
    let impl_clauses: Vec<rustc_middle::ty::Clause<'tcx>> =
        tcx.clauses_of(impl_def_id).clauses.iter().map(|(c, _)| *c).collect();
    allowed.extend(rustc_infer::traits::util::elaborate(tcx, impl_clauses).map(norm));
    let li = tcx.lang_items();
    let sizedness = [li.sized_trait(), li.meta_sized_trait(), li.pointee_sized_trait()];
    for (clause, span) in tcx.clauses_of(impl_fn).clauses.iter() {
        let checked = match clause.kind().skip_binder() {
            ClauseKind::Trait(tp) => !sizedness.contains(&Some(tp.def_id())),
            ClauseKind::Projection(_) => true,
            _ => false,
        };
        if checked && !allowed.contains(&norm(*clause)) {
            return Err(vir::messages::error(
                &ctxt.spans.to_air_span(*span),
                "a trait method implementation cannot have a where-clause that the trait's declaration of the method does not have",
            )
            .help("move the where-clause to the method's declaration in the trait, or remove it"));
        }
    }
    Ok(())
}
