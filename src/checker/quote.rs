// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::cache::memo;
use crate::checker::tc::TypeChecker;
use crate::checker::value::{EMPTY_ENV, RigidHead, Spine, V, Value};
use crate::term::id::ExprId;

impl TypeChecker<'_, '_> {
    pub(crate) fn quote(&mut self, depth: u32, v: V) -> ExprId {
        memo!(
            self.tc_cache.quote_cache,
            (v, depth),
            match self.vals().spine(v) {
                Spine::Apps { fun, args } => {
                    let mut e = self.quote(depth, fun);
                    for i in args {
                        let a = self.quote(depth, self.vals().arg(i));
                        e = self.ctx.mk_app(e, a);
                    }
                    e
                }
                Spine::Proj { prev, name, idx } => {
                    let prefix = self.quote(depth, prev);
                    self.ctx.mk_proj(name, idx, prefix)
                }
                Spine::Empty => match self.val(v) {
                    Value::Proof { .. } => {
                        let term = self.representative(depth, v);
                        self.quote(depth, term)
                    }
                    Value::Sort { level, .. } => self.ctx.mk_sort(level),
                    Value::NatLit { lit, .. } => self
                        .ctx
                        .mk_nat_lit(lit)
                        .expect("quote: nat literal without extension"),
                    Value::Rigid { head, .. } => self.quote_rigid_head(depth, head),
                    Value::Unfold { head, .. } => self.ctx.mk_const(head.name, head.levels),
                    Value::Lam { body, .. } => {
                        let dom = self.lam_domain(depth, v);
                        let fresh = self.mk_bvar_hc(depth, dom);
                        let body = self.apply_closure(depth + 1, body, fresh);
                        let dom_e = self.quote(depth, dom);
                        let body_e = self.quote(depth + 1, body);
                        self.ctx.mk_lambda(dom_e, body_e)
                    }
                    Value::Pi { domain, body, .. } => {
                        let fresh = self.mk_bvar_hc(depth, domain);
                        let body = self.apply_codomain(depth + 1, body, fresh);
                        let dom_e = self.quote(depth, domain);
                        let body_e = self.quote(depth + 1, body);
                        self.ctx.mk_pi(dom_e, body_e)
                    }
                },
            }
        )
    }

    fn quote_rigid_head(&mut self, depth: u32, head: RigidHead) -> ExprId {
        match head {
            RigidHead::StrLit(lit) => self
                .ctx
                .mk_string_lit(lit)
                .expect("quote: string literal without extension"),
            RigidHead::ByteArrayLit(lit) => self.ctx.alloc_expr(crate::term::expr::ExprNode::leaf(
                crate::term::expr::Expr::ByteArrayLit { lit },
            )),
            RigidHead::BVar(lvl, _) => self.ctx.var_at(depth, lvl),
            RigidHead::Const(_, n, ls) => self.ctx.mk_const(n, ls),
        }
    }

    pub(crate) fn value_of(&mut self, e: ExprId) -> V {
        let depth = 0u32;
        let env = EMPTY_ENV;
        self.eval(depth, env, e)
    }
}
