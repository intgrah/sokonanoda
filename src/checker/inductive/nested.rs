// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use super::{CtorHeader, IndTyHeader, InductiveCheckState};
use crate::checker::env::{DeclarInfo, InductiveData};
use crate::checker::tc::TypeChecker;
use crate::outcome::{ensure, ensure_eq};
use crate::term::expr::Expr::App;
use crate::term::hash::FxHashMap;
use crate::term::id::{ExprId, LevelsId};

impl<'x, 't: 'x> TypeChecker<'x, 't> {
    pub(super) fn specialize_nested(
        &mut self,
        t_from_file: &InductiveData,
        unmodified_tys_ctors: Vec<IndTyHeader>,
    ) -> InductiveCheckState {
        let local_params = self
            .open_params(unmodified_tys_ctors[0].ty, t_from_file.num_params)
            .quote_domains(self);

        let mut st =
            InductiveCheckState::new(t_from_file.info.uparams, unmodified_tys_ctors, local_params);
        // Collect the new `NestedNewType` items constructed from any actually nested inductives.
        self.specialize_nested_aux(&mut st);

        for ind in &st.all_inductives_incl_specialized {
            ensure_eq!(self.ctx.loose(ind.ty), 0);
            for c in &ind.ctors {
                ensure_eq!(self.ctx.loose(c.ty), 0);
            }
        }
        st
    }
    fn specialize_nested_aux(&mut self, st: &mut InductiveCheckState) {
        let num_params = st.num_params();
        let mut i = 0usize;
        while i < st.all_inductives_incl_specialized.len() {
            let mut ctors = std::mem::take(&mut st.all_inductives_incl_specialized[i].ctors);
            for ctor in &mut ctors {
                let params = self.open_params(ctor.ty, num_params);
                let fields = self.open_telescope(params.end(), params.result);
                let params = params.quote_domains(self);
                let result = self.quote(fields.end(), fields.result);
                let fields = fields.quote_domains(self);
                let fields_and_result = self.mk_pis_dep(&fields, 0, result);
                let specialized =
                    self.replace_all_nested(fields_and_result, st, 0, &mut FxHashMap::default());
                ctor.ty = self.mk_pis_dep(&params, 0, specialized);
            }
            st.all_inductives_incl_specialized[i].ctors = ctors;
            i += 1;
        }
    }
    fn specialize_header_type(
        &mut self,
        info: DeclarInfo,
        levels: LevelsId,
        params: &[ExprId],
        offset: u16,
        block_params: &[ExprId],
    ) -> ExprId {
        let ty = self.ctx.subst_expr_levels(info.ty, info.uparams, levels);
        let count = u16::try_from(params.len()).expect("parameter count exceeds u16");
        let params_scope = self.open_params(ty, count);
        let body = self.quote(params_scope.end(), params_scope.result);
        let applied = self.ctx.inst_open(body, params);
        let lowered = self.ctx.lower(applied, 0, offset);
        self.mk_pis_dep(block_params, 0, lowered)
    }

    fn replace_if_nested(
        &mut self,
        e: ExprId,
        st: &mut InductiveCheckState,
        offset: u16,
    ) -> Option<ExprId> {
        if !matches!(self.ctx.ex(e), App { .. }) {
            return None;
        }
        let (head, name, levels, args) = self.ctx.unfold_const_apps(e)?;
        let env = self.env;
        let container = env.get_inductive(name)?;
        let (params, indices) = args.split_at_checked(usize::from(container.num_params))?;
        let nested = params.iter().any(|&param| {
            self.ctx.find_const(param, |n| {
                st.all_inductives_incl_specialized
                    .iter()
                    .any(|ind| ind.name == n)
            })
        });
        if !nested {
            return None;
        }
        ensure!(
            !params
                .iter()
                .any(|&p| self.ctx.has_loose_bvar_in(p, 0..offset)),
            "a nested type may only be applied to the block's parameters"
        );

        let applied = self.ctx.foldl_apps(head, params.iter().copied());
        let key = self.ctx.lower(applied, 0, offset);
        let mut specialization = st.specialized_types.get(&key).copied();
        if specialization.is_none() {
            for &member in container.all_ind_names.iter() {
                let InductiveData {
                    info,
                    all_ctor_names,
                    flags,
                    ..
                } = env.get_inductive(member)?;
                let prefix = self.ctx.str1("_nested");
                let base = self.ctx.concat_name(prefix, member);
                let specialized = self.mk_unique_name(base, st);
                let member_head = self.ctx.mk_const(member, levels);
                let applied = self.ctx.foldl_apps(member_head, params.iter().copied());
                let original = self.ctx.lower(applied, 0, offset);
                st.specialized_types.insert(original, specialized);
                st.originals.insert(specialized, (member, original));

                let ty =
                    self.specialize_header_type(*info, levels, params, offset, &st.local_params);
                let mut ctors = Vec::with_capacity(all_ctor_names.len());
                for &ctor_name in all_ctor_names.iter() {
                    let ctor = env.get_constructor(ctor_name)?;
                    let name = self.ctx.replace_pfx(ctor_name, member, specialized);
                    let head = self.ctx.mk_const(ctor_name, levels);
                    let applied = self.ctx.foldl_apps(head, params.iter().copied());
                    st.originals
                        .insert(name, (ctor_name, self.ctx.lower(applied, 0, offset)));
                    ctors.push(CtorHeader {
                        name,
                        ty: self.specialize_header_type(
                            ctor.info,
                            levels,
                            params,
                            offset,
                            &st.local_params,
                        ),
                    });
                }
                let flags = flags.map(|f| {
                    let block = st.flags().unwrap();
                    crate::checker::env::InductiveFlags {
                        is_impredicative: block.is_impredicative || f.is_impredicative,
                        is_k: f.is_k,
                        has_projections: false,
                        has_eta: false,
                        has_large_elim: block.has_large_elim && f.has_large_elim,
                    }
                });
                st.all_inductives_incl_specialized.push(IndTyHeader {
                    flags,
                    name: specialized,
                    ty,
                    ctors,
                });
                if member == name {
                    specialization = Some(specialized);
                }
            }
        }

        let head = self.ctx.mk_const(specialization?, st.uparams);
        let params = u32::from(st.num_params());
        let result = self
            .ctx
            .apply_binders(head, params + u32::from(offset), 0..params);
        Some(self.ctx.foldl_apps(result, indices.iter().copied()))
    }

    fn replace_all_nested(
        &mut self,
        e: ExprId,
        st: &mut InductiveCheckState,
        offset: u16,
        replaced: &mut FxHashMap<(ExprId, u16, usize), ExprId>,
    ) -> ExprId {
        let key = (e, offset, st.all_inductives_incl_specialized.len());
        if let Some(&r) = replaced.get(&key) {
            return r;
        }
        // Try to replace locally before traversing into the lower parts.
        let r = if let Some(eprime) = self.replace_if_nested(e, st, offset) {
            eprime
        } else {
            e.map_children(
                self,
                |tc| &mut tc.ctx,
                |tc, child, binders| tc.replace_all_nested(child, st, offset + binders, replaced),
            )
        };
        replaced.insert(key, r);
        r
    }
}
