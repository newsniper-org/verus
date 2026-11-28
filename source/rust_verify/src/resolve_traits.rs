use crate::rustc_trait_selection::infer::TyCtxtInferExt;
use rustc_hir::def_id::DefId;
use rustc_middle::traits::ImplSource;
use rustc_middle::ty::{GenericArgsRef, TraitRef, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::Span;
use rustc_trait_selection::traits::BuiltinImplSource;
use vir::ast::VirErr;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ResolvedItem<'tcx> {
    FromImpl(DefId, GenericArgsRef<'tcx>),
    FromTrait(DefId, GenericArgsRef<'tcx>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ResolutionResult<'tcx> {
    Unresolved,
    Resolved {
        impl_def_id: DefId,
        impl_args: GenericArgsRef<'tcx>,
        impl_item_args: GenericArgsRef<'tcx>,
        resolved_item: ResolvedItem<'tcx>,
    },
    Builtin(BuiltinImplSource),
}

/// `resolve_trait_item` in the environment of `env_src`; when that leaves the item unresolved
/// because a where-clause of `env_src` satisfies the bound, resolve it without that where-clause
/// (see `rust_to_vir_base::env_without_bound`)
pub(crate) fn resolve_trait_item_in<'tcx>(
    span: Span,
    ctxt: &crate::context::Context<'tcx>,
    env_src: DefId,
    trait_item_id: DefId,
    args: GenericArgsRef<'tcx>,
) -> Result<ResolutionResult<'tcx>, VirErr> {
    let tcx = ctxt.tcx;
    let typing_env = TypingEnv::non_body_analysis(tcx, env_src);
    let res = resolve_trait_item(span, tcx, typing_env, trait_item_id, args)?;
    // (not with aliases, which `resolve_trait_item` normalizes, which could need the where-clause)
    if res == ResolutionResult::Unresolved && !args.has_aliases() {
        let Some(trait_def_id) = tcx.trait_of_assoc(trait_item_id) else { return Ok(res) };
        let trait_ref = TraitRef::new(
            tcx,
            trait_def_id,
            tcx.mk_args(&args[..tcx.generics_of(trait_def_id).count()]),
        );
        if let Some(env) = crate::rust_to_vir_base::env_without_bound(tcx, env_src, trait_ref) {
            // (only into an impl whose functions are in VIR; otherwise the call stays dynamic,
            // and `get_impl_paths` still gives it the edge to the impl)
            if let Ok(ImplSource::UserDefined(u)) =
                tcx.codegen_select_candidate(env.as_query_input(trait_ref))
            {
                if crate::rust_to_vir_base::is_verus_impl(ctxt, u.impl_def_id) {
                    return resolve_trait_item(span, tcx, env, trait_item_id, args);
                }
            }
        }
    }
    Ok(res)
}

pub(crate) fn resolve_trait_item<'tcx>(
    span: Span,
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    trait_item_id: DefId,
    args: GenericArgsRef<'tcx>,
) -> Result<ResolutionResult<'tcx>, VirErr> {
    let Some(trait_def_id) = tcx.trait_of_assoc(trait_item_id) else {
        crate::internal_err!(span, "`resolve_trait_method` called for non-trait item");
    };

    let normalized_args =
        tcx.normalize_erasing_regions(typing_env, rustc_middle::ty::Unnormalized::new_wip(args));
    let trait_ref = TraitRef::new(tcx, trait_def_id, normalized_args);

    let pseudo_canonical_inp =
        rustc_middle::ty::PseudoCanonicalInput { typing_env, value: trait_ref };
    let candidate = tcx.codegen_select_candidate(pseudo_canonical_inp);

    match candidate {
        Ok(ImplSource::UserDefined(impl_data)) => {
            // Based on the implementation of resolve_associated_item
            // from rustc_ty_utils/src/instance.rs

            let impl_def_id = impl_data.impl_def_id;

            let trait_def = tcx.trait_def(trait_def_id);

            // The 'leaf_def' gives us the most specialized version of the item
            let ancestors = trait_def.ancestors(tcx, impl_data.impl_def_id);
            let Ok(ancestors) = ancestors else {
                crate::internal_err!(span, "ancestors failed");
            };
            let leaf_def = ancestors.leaf_def(tcx, trait_item_id);
            let Some(leaf_def) = leaf_def else {
                crate::internal_err!(span, "`leaf_def` failed");
            };

            // Get the args you would use to instantiate the impl item.
            // (This works even if there is no "real" impl item because we're using
            // the trait default impl instead)
            let typing_env = typing_env.with_post_analysis_normalized(tcx);
            let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(typing_env);
            let args0 = args.rebase_onto(tcx, trait_def_id, impl_data.args);
            let args1 = rustc_trait_selection::traits::translate_args(
                &infcx,
                param_env,
                impl_data.impl_def_id,
                args0,
                leaf_def.defining_node,
            );
            let impl_item_args = infcx.tcx.erase_and_anonymize_regions(args1);

            let item_def_id = leaf_def.item.def_id;

            let resolved_item = match tcx.impl_of_assoc(item_def_id) {
                Some(impl_def_id_containing_item) => {
                    if impl_def_id_containing_item != impl_def_id {
                        crate::internal_err!(
                            span,
                            "ImplDefIds don't match; this may be caused by the use of the unstable specialization feature"
                        );
                    }
                    ResolvedItem::FromImpl(item_def_id, impl_item_args)
                }
                None => ResolvedItem::FromTrait(item_def_id, args),
            };

            Ok(ResolutionResult::Resolved {
                impl_def_id: impl_data.impl_def_id,
                impl_args: impl_data.args,
                impl_item_args,
                resolved_item,
            })
        }
        Ok(ImplSource::Builtin(b, _)) => Ok(ResolutionResult::Builtin(*b)),
        Ok(ImplSource::Param(_)) => Ok(ResolutionResult::Unresolved),
        Err(_) => {
            crate::internal_err!(span, "`codegen_select_candidate` failed");
        }
    }
}
