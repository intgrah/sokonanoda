// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use super::InductiveCheckState;
use crate::checker::env::Declar;
use crate::checker::tc::TypeChecker;
use crate::outcome::reject;
use crate::term::expr::Expr::{Lambda, Pi};
use crate::term::id::{ExprId, NameId};
use std::sync::Arc;

impl TypeChecker<'_, '_> {
    fn restore_replace(&mut self, st: &InductiveCheckState, e: ExprId, depth: u16) -> ExprId {
        let n = st.local_params.len();
        if let Some((_, name, _, args)) = self.ctx.unfold_const_apps(e)
            && let Some(&(_, original)) = st.originals.get(&name)
        {
            let inner = self.inst_params_at(original, n, depth);
            return self.ctx.foldl_apps(inner, args[n..].iter().copied());
        }
        let expr = self
            .ctx
            .ex(e)
            .map_children(|child, binders| self.restore_replace(st, child, depth + binders));
        self.ctx.rebuild_expr(e, expr)
    }

    fn restore_e(&mut self, st: &InductiveCheckState, e: ExprId) -> ExprId {
        let is_pi = matches!(self.ctx.ex(e), Pi { .. });
        let mut body = e;
        for _ in &st.local_params {
            body = match self.ctx.ex(body) {
                Pi { body, .. } if is_pi => body,
                Lambda { body, .. } if !is_pi => body,
                _ => reject!("malformed recursor"),
            };
        }
        let body = self.restore_replace(st, body, 0);
        if is_pi {
            self.mk_pis_dep(&st.local_params, 0, body)
        } else {
            self.mk_lambdas_dep(&st.local_params, body)
        }
    }

    pub(super) fn restore_recursors(
        &mut self,
        st: &InductiveCheckState,
        recursors: &mut [Declar],
        ind_names: &Arc<[NameId]>,
    ) {
        for (i, decl) in recursors.iter_mut().enumerate() {
            let Declar::Recursor(rec) = decl else {
                unreachable!()
            };
            rec.info.ty = self.restore_e(st, rec.info.ty);
            rec.all_inductives = ind_names.clone();
            for rule in Arc::make_mut(&mut rec.rec_rules) {
                rule.val = self.restore_e(st, rule.val);
                if i >= ind_names.len() {
                    rule.ctor_name = st.originals[&rule.ctor_name].0;
                }
            }
        }
    }
}
