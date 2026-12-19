// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::env::Declar;
use crate::checker::eval::{Projection, Substitution};
use crate::checker::tc::{InferFlag, TypeChecker};
use crate::checker::value::{
    C, Codomain, ConstKind, E, EMPTY_CTX, EMPTY_ENV, RigidHead, Type, V, Value,
};
use crate::outcome::{ensure, reject};
use crate::term::expr::{Expr, StoredExpr};
use crate::term::id::{ExprId, LevelId, LevelsId, NameId};

use Expr::{App, Const, Lambda, Let, NatLit, Pi, Proj, Sort, StringLit, Var};
use InferFlag::{Check, InferOnly};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CheckScope {
    Unchecked,
    NoUparams,
    Under(LevelsId),
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct CachedType {
    pub(crate) result: V,
    pub(crate) checked_under: CheckScope,
}

impl TypeChecker<'_, '_> {
    fn uparam_scope(&self) -> CheckScope {
        match self.declar_info {
            Some(info) => CheckScope::Under(info.uparams),
            None => CheckScope::NoUparams,
        }
    }

    pub(crate) fn ensure_sort_v(&mut self, depth: u32, v: V) -> LevelId {
        match self.force_all_val(depth, v) {
            Value::Sort { level, .. } => level,
            _ => reject!("expected a sort"),
        }
    }

    pub(crate) fn infer_sort_of_v(
        &mut self,
        flag: InferFlag,
        depth: u32,
        env: E,
        ctx: C,
        e: ExprId,
    ) -> LevelId {
        let t = self.infer_value(flag, depth, env, ctx, e);
        self.ensure_sort_v(depth, t)
    }

    pub(super) fn lit_inductive_type(&mut self, n: Option<NameId>) -> V {
        let name = n.expect("infer: literal type name missing");
        let levels = self.ctx.alloc_levels(&[]);
        self.mk_head_hc(RigidHead::Const(ConstKind::Inductive, name, levels))
    }

    #[inline(always)]
    pub(crate) fn infer_value(
        &mut self,
        flag: InferFlag,
        depth: u32,
        env: E,
        ctx: C,
        e: ExprId,
    ) -> V {
        let node = *self.ctx.stored(e);
        if let Var { dbj_idx } = node.expr {
            return self
                .vals()
                .ctx_lookup(ctx, dbj_idx)
                .expect("loose bvar in infer");
        }
        self.infer_node(flag, depth, env, ctx, e, node)
    }

    #[inline(never)]
    fn infer_node(
        &mut self,
        flag: InferFlag,
        depth: u32,
        env: E,
        ctx: C,
        e: ExprId,
        node: StoredExpr,
    ) -> V {
        match node.expr {
            Var { dbj_idx } => {
                return self
                    .vals()
                    .ctx_lookup(ctx, dbj_idx)
                    .expect("loose bvar in infer");
            }
            Sort { level } => {
                if let (Check, Some(info)) = (flag, self.declar_info)
                    && !self.ctx.leaf_checked(e)
                {
                    ensure!(
                        self.ctx.all_uparams_defined(level, info.uparams),
                        "universe parameter not declared by the current declaration"
                    );
                    self.ctx.mark_leaf_checked(e);
                }
                let sc = self.ctx.succ(level);
                let sc = self.ctx.simplify(sc);
                return self.mk_sort_hc(sc);
            }
            Const { name, levels } => {
                if let (Check, Some(info)) = (flag, self.declar_info)
                    && !self.ctx.leaf_checked(e)
                {
                    for &l in self.ctx.levels(levels) {
                        ensure!(self.ctx.all_uparams_defined(l, info.uparams));
                    }
                    self.ctx.mark_leaf_checked(e);
                }
                return self.const_head_type(name, levels);
            }
            NatLit { .. } => {
                assert!(self.nat_extension);
                return self.lit_inductive_type(self.ctx.export_file.name_cache.nat);
            }
            StringLit { .. } => {
                assert!(self.ctx.export_file.config.string_extension);
                return self.lit_inductive_type(self.ctx.export_file.name_cache.string);
            }
            App { .. } | Lambda { .. } | Pi { .. } | Let { .. } | Proj { .. } => {}
        }

        let env = self.prune_env(env, node.mask);
        let key = (env, e);
        let scope = self.uparam_scope();
        if let Some(cached) = self.tc_cache.type_cache.get(&key)
            && (flag == InferOnly || cached.checked_under == scope)
        {
            return cached.result;
        }

        let reusable = match self.declar_info {
            Some(info)
                if flag == Check && self.ordered_declaration && node.mask == 0 && !e.is_local() =>
            {
                Some(info.uparams)
            }
            _ => None,
        };
        let known = reusable.is_some_and(|u| *self.ctx.checked_closed_slot(e) == (e, u));
        let requested = flag;
        let flag = if known { InferOnly } else { flag };

        let r = match node.expr {
            App { .. } => self.infer_app_v(flag, depth, env, ctx, e),
            Lambda { binder_type, body } => {
                let dom = self.eval(depth, env, binder_type);
                if flag == Check {
                    self.infer_sort_of_v(flag, depth, env, ctx, binder_type);
                }
                let local = self.vals_mut().fresh_local(dom);
                let env = self.env_extend(env, local);
                let ctx = self.ctx_extend(ctx, dom);
                let ty = self.infer_value(flag, depth + 1, env, ctx, body);
                self.vals_mut().abstract_pi(local, ty)
            }
            Pi { binder_type, body } => {
                let l1 = self.infer_sort_of_v(flag, depth, env, ctx, binder_type);
                let dom = self.eval(depth, env, binder_type);
                let fresh = self.mk_bvar_hc(depth, dom);
                let env2 = self.env_extend(env, fresh);
                let ctx2 = self.ctx_extend(ctx, dom);
                let l2 = self.infer_sort_of_v(flag, depth + 1, env2, ctx2, body);
                let im = self.ctx.imax(l1, l2);
                let im = self.ctx.simplify(im);
                self.mk_sort_hc(im)
            }
            Let {
                binder_type,
                val,
                body,
                ..
            } => {
                let dom = self.eval(depth, env, binder_type);
                let val_ty = if flag == Check {
                    self.infer_sort_of_v(flag, depth, env, ctx, binder_type);
                    self.check_value(depth, env, ctx, val, Type::Known(dom))
                } else {
                    None
                };
                let env2 = self.bind_argument(depth, env, body, env, val, val_ty);
                let ctx2 = self.ctx_extend(ctx, dom);
                self.infer_value(flag, depth, env2, ctx2, body)
            }
            Proj {
                ty_name,
                idx,
                structure,
            } => {
                let ty = self.infer_value(flag, depth, env, ctx, structure);
                self.projection_type(depth, ty, ty_name, idx, Projection::Expr(env, structure))
                    .force(self, depth)
            }
            _ => unreachable!(),
        };

        if let (Some(u), false) = (reusable, known) {
            *self.ctx.checked_closed_slot(e) = (e, u);
        }
        let checked_under = if requested == Check {
            scope
        } else {
            CheckScope::Unchecked
        };
        self.tc_cache.type_cache.insert(
            key,
            CachedType {
                result: r,
                checked_under,
            },
        );
        r
    }

    #[inline(never)]
    fn infer_app_v(&mut self, flag: InferFlag, depth: u32, env: E, ctx: C, e: ExprId) -> V {
        let (head, rev_args) = self.ctx.peel_apps(e, self.ctx.mask(e) != 0);
        let mut ty = Type::Known(self.infer_value(flag, depth, env, ctx, head));
        let mut args = rev_args.iter().rev();
        while let Some(&arg) = args.next() {
            let (domain, body) = ty.binder(self, depth);
            let arg_ty = if flag == Check {
                self.check_value(depth, env, ctx, arg, domain)
            } else {
                None
            };
            ty = match body {
                Codomain::Eval(clo) => {
                    let env = self.bind_argument(depth, clo.env, clo.body, env, arg, arg_ty);
                    Type::Delayed(env, clo.body)
                }
                Codomain::Abstract { local, ty } if ty < local => Type::Known(ty),
                Codomain::Abstract { local, mut ty } => {
                    let arg = self.eval_typed(depth, env, arg, arg_ty);
                    let mut subst = Substitution::new(local, arg);
                    while let Value::Pi {
                        domain,
                        body: Codomain::Abstract { local, ty: body },
                    } = self.val(ty)
                        && let Some(&arg) = args.next()
                    {
                        let actual = if flag == Check {
                            let domain = self.replace(depth, domain, &mut subst);
                            self.check_value(depth, env, ctx, arg, Type::Known(domain))
                        } else {
                            None
                        };
                        if body >= local {
                            subst.bind(local, self.eval_typed(depth, env, arg, actual));
                        }
                        ty = body;
                    }
                    Type::Known(self.replace(depth, ty, &mut subst))
                }
            };
        }
        ty.force(self, depth)
    }

    fn check_value(
        &mut self,
        mut depth: u32,
        mut env: E,
        mut ctx: C,
        mut e: ExprId,
        mut expected: Type,
    ) -> Option<V> {
        let outer = depth;
        let mut node = *self.ctx.stored(e);
        while let Lambda { binder_type, body } = node.expr {
            let (domain, codomain) = expected.binder(self, depth);
            let fresh;
            (env, ctx, fresh) = self.check_binder(depth, env, ctx, binder_type, domain);
            depth += 1;
            expected = self.instantiate(depth, codomain, fresh);
            e = body;
            node = *self.ctx.stored(e);
        }
        let actual = self.infer_node(Check, depth, env, ctx, e, node);
        let want = expected.force(self, depth);
        ensure!(self.conv_types_at(depth, want, actual), "type mismatch");
        (depth == outer).then_some(actual)
    }

    fn check_binder(
        &mut self,
        depth: u32,
        env: E,
        ctx: C,
        binder_type: ExprId,
        domain: Type,
    ) -> (E, C, V) {
        self.infer_sort_of_v(Check, depth, env, ctx, binder_type);
        let dom = self.eval(depth, env, binder_type);
        if !matches!(domain, Type::Delayed(scope, ty) if scope == env && ty == binder_type) {
            let want = domain.force(self, depth);
            ensure!(
                self.conv_types_at(depth, want, dom),
                "lambda domain mismatch"
            );
        }
        let fresh = self.mk_bvar_hc(depth, dom);
        (
            self.env_extend(env, fresh),
            self.ctx_extend(ctx, dom),
            fresh,
        )
    }

    pub(crate) fn check_declar_info_v(&mut self, d: &Declar) {
        let info = d.info();
        ensure!(
            self.ctx.no_dupes_all_params(info.uparams),
            "duplicate universe parameters in declaration"
        );
        let mut ty = info.ty;
        let mut value = match d {
            Declar::Definition { val, .. }
            | Declar::Theorem { val, .. }
            | Declar::Opaque { val, .. } => Some(*val),
            _ => None,
        };
        let (mut depth, mut env, mut ctx) = (0, EMPTY_ENV, EMPTY_CTX);
        while let Some(val) = value
            && let Lambda { binder_type, body } = self.ctx.ex(val)
            && let Pi {
                binder_type: domain,
                body: codomain,
            } = self.ctx.ex(ty)
        {
            if binder_type != domain {
                self.infer_sort_of_v(Check, depth, env, ctx, domain);
            }
            (env, ctx, _) =
                self.check_binder(depth, env, ctx, binder_type, Type::Delayed(env, domain));
            depth += 1;
            value = Some(body);
            ty = codomain;
        }
        let sort = self.infer_sort_of_v(Check, depth, env, ctx, ty);
        if let Declar::Theorem { .. } = d {
            ensure!(
                self.ctx.is_always_zero(sort),
                "theorem type must be Prop (sort 0)"
            );
        }
        if let Some(val) = value {
            self.check_value(depth, env, ctx, val, Type::Delayed(env, ty));
        }
    }
}
