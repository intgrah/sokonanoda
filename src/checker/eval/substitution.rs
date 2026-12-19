use crate::checker::tc::TypeChecker;
use crate::checker::value::{Closure, Codomain, E, EnvView, FAR, Spine, SpineArgs, V, Value};
use crate::term::hash::FxHashMap;

pub(crate) struct Substitution {
    first: (V, V),
    values: FxHashMap<V, V>,
    envs: FxHashMap<E, E>,
}

impl Substitution {
    pub(crate) fn new(local: V, arg: V) -> Self {
        Self {
            first: (local, arg),
            values: FxHashMap::default(),
            envs: FxHashMap::default(),
        }
    }

    pub(crate) fn bind(&mut self, local: V, arg: V) {
        let mut binding = (local, arg);
        if local < self.first.0 {
            std::mem::swap(&mut self.first, &mut binding);
        }
        self.values.insert(binding.0, binding.1);
    }
}

impl TypeChecker<'_, '_> {
    pub(crate) fn replace(&mut self, depth: u32, v: V, subst: &mut Substitution) -> V {
        let (local, arg) = subst.first;
        if v <= local {
            return if v == local { arg } else { v };
        }
        if let Some(&value) = subst.values.get(&v) {
            return value;
        }
        let result = match self.vals().spine(v) {
            Spine::Apps { fun, args } => {
                let f = self.replace(depth, fun, subst);
                let mut changed = f != fun;
                let mut xs = SpineArgs::with_capacity(args.len());
                for i in args {
                    let a = self.vals().arg(i);
                    let x = self.replace(depth, a, subst);
                    changed |= x != a;
                    xs.push(x);
                }
                if changed {
                    self.apply_many(depth, f, &xs)
                } else {
                    v
                }
            }
            Spine::Proj { prev, name, idx } => {
                let f = self.replace(depth, prev, subst);
                if f == prev {
                    v
                } else {
                    self.do_proj(depth, name, idx, f)
                }
            }
            Spine::Empty => match self.val(v) {
                Value::Proof {
                    proposition,
                    env,
                    term,
                } => {
                    let prop = self.replace(depth, proposition, subst);
                    let scope = self.replace_env(depth, env, subst);
                    if prop == proposition && scope == env {
                        v
                    } else {
                        self.vals_mut().mk_proof(prop, scope, term)
                    }
                }
                Value::Lam { binder_type, body } => {
                    let env = self.replace_env(depth, body.env, subst);
                    if env == body.env {
                        v
                    } else {
                        self.vals_mut().mk_lam(binder_type, Closure { env, ..body })
                    }
                }
                Value::Pi {
                    domain,
                    body: Codomain::Eval(clo),
                } => {
                    let dom = self.replace(depth, domain, subst);
                    let env = self.replace_env(depth, clo.env, subst);
                    if dom == domain && env == clo.env {
                        v
                    } else {
                        self.vals_mut().mk_pi(dom, Closure { env, ..clo })
                    }
                }
                Value::Pi {
                    domain,
                    body: Codomain::Abstract { local: x, ty },
                } => {
                    let dom = self.replace(depth, domain, subst);
                    let x = if dom == domain {
                        x
                    } else {
                        *subst
                            .values
                            .entry(x)
                            .or_insert_with(|| self.vals_mut().fresh_local(dom))
                    };
                    let body = self.replace(depth + 1, ty, subst);
                    if dom == domain && body == ty {
                        v
                    } else {
                        self.vals_mut().abstract_pi(x, body)
                    }
                }
                Value::Sort { .. }
                | Value::NatLit { .. }
                | Value::StrLit { .. }
                | Value::Rigid { .. }
                | Value::Unfold { .. } => return v,
            },
        };
        subst.values.insert(v, result);
        result
    }

    fn replace_env(&mut self, depth: u32, env: E, subst: &mut Substitution) -> E {
        if let Some(&value) = subst.envs.get(&env) {
            return value;
        }
        let result = match self.vals().env_view(env) {
            EnvView::Nil => return env,
            EnvView::Cons { v, parent } => {
                let parent = self.replace_env(depth, parent, subst);
                let v = self.replace(depth, v, subst);
                self.env_extend(parent, v)
            }
            EnvView::Framed {
                mask,
                start,
                cut,
                rest,
            } => {
                let near = mask & !FAR;
                let mut slots = SpineArgs::new();
                let mut changed = false;
                for i in start..start + near.count_ones() as usize {
                    let slot = self.vals().env_slot(i);
                    let value = self.replace(depth, slot, subst);
                    changed |= value != slot;
                    slots.push(value);
                }
                let tail = rest.map(|r| self.replace_env(depth, r, subst));
                if !changed && tail == rest {
                    env
                } else {
                    let lsub = self.vals().env_lsub(env);
                    let start = self.vals().env_slots_end();
                    for v in slots {
                        self.vals_mut().push_env_slot(v);
                    }
                    let (result, fresh) = self.frame(near, start, cut, tail, lsub);
                    if !fresh {
                        self.vals_mut().drop_env_slots(start);
                    }
                    result
                }
            }
        };
        subst.envs.insert(env, result);
        result
    }
}
