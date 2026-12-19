// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::cache::{Reset, SESSION, SMALL};
use crate::checker::infer::CachedType;
use crate::checker::ptrmap::PtrMap;
use crate::term::expr::{FAR_VARS, NEAR_VARS};
use crate::term::hash::GOLDEN;
use crate::term::id::{BigId, ByteArrayId, ExprId, LevelId, LevelsId, NameId, StrId};
use hashbrown::{HashTable, hash_table::Entry};
use std::ops::Range;

macro_rules! store_ids {
    ($($name:ident),*) => {
        $(
            #[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
            pub struct $name(u32);

            impl $name {
                #[inline(always)]
                fn index(self) -> usize {
                    self.0 as usize
                }

                #[inline(always)]
                pub(crate) fn raw(self) -> u32 {
                    self.0
                }
            }
        )*
    };
}

store_ids!(VId, EnvId, LsubId);

#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CtxId(u32);

impl CtxId {
    #[inline(always)]
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[inline(always)]
fn at<T>(items: &[T], i: usize) -> &T {
    debug_assert!(i < items.len());
    unsafe { items.get_unchecked(i) }
}

#[inline(always)]
fn at_mut<T>(items: &mut [T], i: usize) -> &mut T {
    debug_assert!(i < items.len());
    unsafe { items.get_unchecked_mut(i) }
}

#[inline(always)]
fn next_id(len: usize) -> u32 {
    u32::try_from(len)
        .ok()
        .filter(|&i| i < 1 << 31)
        .expect("value store exceeds 2^31 entries")
}

pub type V = VId;
pub type E = EnvId;
pub type C = CtxId;
pub type S = VId;
pub type CellId = VId;
pub(crate) type SpineArgs = smallvec::SmallVec<[V; 8]>;

pub(crate) const EMPTY_ENV: E = EnvId(0);
pub(crate) const DUMMY: V = VId(0);
pub(crate) const EMPTY_CTX: C = CtxId(0);

#[derive(Debug, Clone, Copy)]
pub struct Closure {
    pub env: E,
    pub body: ExprId,
}

#[derive(Debug, Clone, Copy)]
pub enum Codomain {
    Eval(Closure),
    Abstract { local: V, ty: V },
}

#[derive(Debug, Clone, Copy)]
pub enum RigidHead {
    StrLit(StrId),
    ByteArrayLit(ByteArrayId),
    BVar(u32, V),
    Const(ConstKind, NameId, LevelsId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConstKind {
    Axiom,
    Ctor,
    Recursor,
    Quot,
    Inductive,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub(crate) enum KeyTag {
    Dummy,
    Sort,
    NatLit,
    StrLit,
    ByteArrayLit,
    BVar,
    Axiom,
    Ctor,
    Recursor,
    QuotConst,
    Inductive,
    Unfold,
    Lam,
    Pi,
    LevelSub,
    Proof,
}

impl KeyTag {
    #[inline]
    pub(crate) fn u64(self) -> u64 {
        self as u64
    }
}

impl VT {
    #[inline]
    pub(crate) fn tag(self) -> KeyTag {
        match self {
            VT::Dummy => KeyTag::Dummy,
            VT::Sort => KeyTag::Sort,
            VT::NatLit => KeyTag::NatLit,
            VT::StrLit => KeyTag::StrLit,
            VT::ByteArrayLit => KeyTag::ByteArrayLit,
            VT::BVar => KeyTag::BVar,
            VT::Const(ConstKind::Axiom) => KeyTag::Axiom,
            VT::Const(ConstKind::Ctor) => KeyTag::Ctor,
            VT::Const(ConstKind::Recursor) => KeyTag::Recursor,
            VT::Const(ConstKind::Quot) => KeyTag::QuotConst,
            VT::Const(ConstKind::Inductive) => KeyTag::Inductive,
            VT::Unfold => KeyTag::Unfold,
            VT::Lam => KeyTag::Lam,
            VT::Pi => KeyTag::Pi,
            VT::Proof => KeyTag::Proof,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct UnfoldHead {
    pub name: NameId,
    pub levels: LevelsId,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Fibre {
    Proof,
    Data,
}

#[derive(Clone, Copy)]
pub(crate) enum Type {
    Known(V),
    Delayed(E, ExprId),
}

#[derive(Clone, Copy)]
enum TypeMemo {
    Conversion(Type),
    Synthesized(CachedType),
}

#[derive(Debug, Clone, Copy)]
pub enum Value {
    Proof {
        proposition: V,
        env: E,
        term: ExprId,
    },
    Rigid {
        head: RigidHead,
        spine: S,
    },
    Unfold {
        head: UnfoldHead,
        spine: S,
        head_value: CellId,
    },
    Lam {
        binder_type: ExprId,
        body: Closure,
    },
    Pi {
        domain: V,
        body: Codomain,
    },
    Sort {
        level: LevelId,
    },
    NatLit {
        lit: BigId,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum VT {
    Dummy,
    Sort,
    NatLit,
    StrLit,
    ByteArrayLit,
    BVar,
    Const(ConstKind),
    Unfold,
    Lam,
    Pi,
    Proof,
}

const SPINE_PROJ: u8 = 1;
const HAS_BVAR: u8 = 2;
const HEAD_ACTIVE: u8 = 4;
const IS_APP: u8 = 8;
const IS_PROJ: u8 = 16;
const PROOF_FIBRE: u8 = 32;
const DATA_FIBRE: u8 = 64;
const SPINE_FLAGS: u8 = SPINE_PROJ | HAS_BVAR | HEAD_ACTIVE;

#[derive(Clone, Copy)]
struct VNode {
    kind: VT,
    flags: u8,
    loose: u16,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    step: u32,
    whnf: u32,
    ty: u32,
}

const _: () = assert!(size_of::<VNode>() == 32);

#[inline(always)]
fn is_spine(n: &VNode) -> bool {
    n.flags & (IS_APP | IS_PROJ) != 0
}

#[inline(always)]
fn spine_head(v: V, n: &VNode) -> V {
    if is_spine(n) { VId(n.c) } else { v }
}

#[inline(always)]
fn spine_len(n: &VNode) -> u32 {
    if is_spine(n) { n.d } else { 0 }
}

const BLANK: VNode = VNode {
    kind: VT::Dummy,
    flags: 0,
    loose: 0,
    a: 0,
    b: 0,
    c: 0,
    d: 0,
    step: 0,
    whnf: 0,
    ty: 0,
};

#[inline]
pub fn kmix(a: u64, b: u64) -> u64 {
    (a ^ b).wrapping_mul(GOLDEN).rotate_left(29)
}

const KEY_PRESENT: u64 = 1 << 63;

#[inline]
fn seal((d, closed): (u64, bool)) -> u64 {
    (d & !1) | u64::from(closed) | KEY_PRESENT
}

#[inline]
fn const_key(tag: KeyTag, n: NameId, ls: LevelsId) -> u64 {
    kmix(kmix(tag.u64(), u64::from(n.raw())), u64::from(ls.raw()))
}

#[derive(Debug, Clone, Copy)]
pub struct LevelSub {
    pub ks: LevelsId,
    pub vs: LevelsId,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum EnvTag {
    Nil,
    Cons,
    Framed,
}

const NO_ENV: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct EnvNode {
    mask: u64,
    a: u32,
    b: u32,
    len: u32,
    lsub: u32,
    tag: EnvTag,
    cut: u8,
}

const NIL_ENV_NODE: EnvNode = EnvNode {
    mask: 0,
    a: 0,
    b: NO_ENV,
    len: 0,
    lsub: 0,
    tag: EnvTag::Nil,
    cut: 0,
};

#[inline(always)]
fn lsub_code(lsub: Option<LsubId>) -> u32 {
    lsub.map_or(0, |l| l.0 + 1)
}

#[derive(Clone, Copy)]
pub(crate) enum EnvView {
    Nil,
    Cons {
        v: V,
        parent: E,
    },
    Framed {
        mask: u64,
        start: usize,
        cut: u32,
        rest: Option<E>,
    },
}

pub(crate) const FAR: u64 = FAR_VARS;
pub(crate) const NEAR: u32 = NEAR_VARS as u32;

#[derive(Clone, Copy)]
struct CtxNode {
    ty: V,
    run: u32,
    rest: C,
}

#[derive(Debug, Clone)]
pub enum Spine {
    Empty,
    Apps { fun: V, args: Range<usize> },
    Proj { prev: V, name: NameId, idx: u16 },
}

pub(crate) struct Vals {
    nodes: Vec<VNode>,
    keys: Vec<u64>,
    table: PtrMap<(u64, u64, u32), V>,
    apps: HashTable<(u64, V)>,
    args: Vec<V>,
    memoized: Vec<V>,
    types: Vec<TypeMemo>,
    envs: Vec<EnvNode>,
    env_slots: Vec<V>,
    env_table: PtrMap<(E, V), E>,
    frames: PtrMap<u64, E>,
    nils: PtrMap<LsubId, E>,
    ctxs: Vec<CtxNode>,
    lsubs: Vec<LevelSub>,
}

impl Vals {
    pub(crate) fn new() -> Self {
        let mut vals = Vals {
            nodes: Vec::new(),
            keys: Vec::new(),
            table: Reset::with_cap(SESSION),
            apps: HashTable::new(),
            args: Vec::new(),
            memoized: Vec::new(),
            types: Vec::new(),
            envs: Vec::new(),
            env_slots: Vec::new(),
            env_table: Reset::with_cap(SESSION),
            frames: Reset::with_cap(SESSION),
            nils: Reset::with_cap(SMALL),
            ctxs: Vec::new(),
            lsubs: Vec::new(),
        };
        vals.clear();
        vals
    }

    pub(crate) fn clear(&mut self) {
        self.nodes.clear();
        self.keys.clear();
        self.table.reset_shrink();
        self.apps.clear();
        self.args.clear();
        self.memoized.clear();
        self.types.clear();
        self.envs.clear();
        self.env_slots.clear();
        self.env_table.reset_shrink();
        self.frames.reset_shrink();
        self.nils.reset();
        self.ctxs.clear();
        self.lsubs.clear();
        self.nodes.push(BLANK);
        self.envs.push(NIL_ENV_NODE);
        self.ctxs.push(CtxNode {
            ty: DUMMY,
            run: 0,
            rest: EMPTY_CTX,
        });
    }

    pub(crate) fn clear_memos(&mut self) {
        self.types.clear();
        for v in self.memoized.drain(..) {
            let n = at_mut(&mut self.nodes, v.index());
            n.step = 0;
            n.whnf = 0;
            n.ty = 0;
            n.flags &= !(PROOF_FIBRE | DATA_FIBRE);
        }
    }

    #[inline(always)]
    fn memo_node(&mut self, v: V) -> &mut VNode {
        let n = at_mut(&mut self.nodes, v.index());
        if n.step | n.whnf | n.ty == 0 && n.flags & (PROOF_FIBRE | DATA_FIBRE) == 0 {
            self.memoized.push(v);
        }
        at_mut(&mut self.nodes, v.index())
    }

    pub(crate) fn reset(&mut self, keep: usize) {
        let held = self.nodes.capacity() * size_of::<VNode>()
            + self.args.capacity() * size_of::<V>()
            + self.types.capacity() * size_of::<TypeMemo>()
            + self.keys.capacity() * size_of::<u64>()
            + self.envs.capacity() * size_of::<EnvNode>()
            + self.env_slots.capacity() * size_of::<V>()
            + self.ctxs.capacity() * size_of::<CtxNode>()
            + self.lsubs.capacity() * size_of::<LevelSub>();
        if held > keep {
            *self = Vals::new();
        } else {
            self.clear();
        }
    }

    pub(crate) fn used_bytes(&self) -> usize {
        self.nodes.len() * size_of::<VNode>()
            + self.args.len() * size_of::<V>()
            + self.types.len() * size_of::<TypeMemo>()
            + self.keys.len() * size_of::<u64>()
            + self.envs.len() * size_of::<EnvNode>()
            + self.env_slots.len() * size_of::<V>()
            + self.ctxs.len() * size_of::<CtxNode>()
            + self.lsubs.len() * size_of::<LevelSub>()
    }

    #[inline(always)]
    fn node(&self, v: V) -> &VNode {
        at(&self.nodes, v.index())
    }

    #[inline(always)]
    pub(crate) fn val(&self, v: V) -> Value {
        let n = self.node(v);
        let head = |vals: &Self| {
            let h = spine_head(v, n);
            let hn = vals.node(h);
            (h, hn.a, hn.b)
        };
        let rigid = |head: RigidHead| Value::Rigid { head, spine: v };
        match n.kind {
            VT::Proof => Value::Proof {
                proposition: VId(n.a),
                env: EnvId(n.b),
                term: ExprId::from_raw(n.c),
            },
            VT::Sort => Value::Sort {
                level: LevelId::from_raw(n.a),
            },
            VT::NatLit => Value::NatLit {
                lit: BigId::from_raw(n.a),
            },
            VT::StrLit => rigid(RigidHead::StrLit(StrId::from_raw(head(self).1))),
            VT::ByteArrayLit => rigid(RigidHead::ByteArrayLit(ByteArrayId::from_raw(head(self).1))),
            VT::Lam => Value::Lam {
                binder_type: ExprId::from_raw(n.b),
                body: Closure {
                    env: EnvId(n.a),
                    body: ExprId::from_raw(n.c),
                },
            },
            VT::Pi => Value::Pi {
                domain: VId(n.a),
                body: if n.d == 0 {
                    Codomain::Eval(Closure {
                        env: EnvId(n.b),
                        body: ExprId::from_raw(n.c),
                    })
                } else {
                    Codomain::Abstract {
                        local: VId(n.d),
                        ty: VId(n.c),
                    }
                },
            },
            VT::BVar => {
                let (_, a, b) = head(self);
                rigid(RigidHead::BVar(a, VId(b)))
            }
            VT::Const(kind) => {
                let (_, a, b) = head(self);
                rigid(RigidHead::Const(
                    kind,
                    NameId::from_raw(a),
                    LevelsId::from_raw(b),
                ))
            }
            VT::Unfold => {
                let (h, a, b) = head(self);
                Value::Unfold {
                    head: UnfoldHead {
                        name: NameId::from_raw(a),
                        levels: LevelsId::from_raw(b),
                    },
                    spine: v,
                    head_value: h,
                }
            }
            VT::Dummy => unreachable!("the reserved value node is never read"),
        }
    }

    #[inline(always)]
    pub(crate) fn spine(&self, s: S) -> Spine {
        let n = self.node(s);
        if n.flags & IS_APP != 0 {
            Spine::Apps {
                fun: VId(n.a),
                args: self.app_range(n),
            }
        } else if n.flags & IS_PROJ != 0 {
            Spine::Proj {
                prev: VId(n.a),
                name: NameId::from_raw(n.b),
                idx: n.loose,
            }
        } else {
            Spine::Empty
        }
    }

    #[inline(always)]
    pub(crate) fn kind(&self, v: V) -> VT {
        self.node(v).kind
    }

    #[inline(always)]
    pub(crate) fn is_inert_neutral(&self, v: V) -> bool {
        let n = self.node(v);
        matches!(n.kind, VT::BVar | VT::Const(_) | VT::Unfold) && n.flags & HEAD_ACTIVE == 0
    }

    #[inline(always)]
    pub(crate) fn is_neutral(&self, v: V) -> bool {
        matches!(
            self.node(v).kind,
            VT::BVar | VT::Const(_) | VT::Unfold | VT::StrLit | VT::ByteArrayLit
        )
    }

    #[inline(always)]
    pub(crate) fn constant_head(&self, v: V) -> Option<(NameId, LevelsId)> {
        let n = self.node(v);
        if n.flags & SPINE_PROJ != 0 || !matches!(n.kind, VT::Unfold | VT::Const(_)) {
            return None;
        }
        let h = self.node(spine_head(v, n));
        Some((NameId::from_raw(h.a), LevelsId::from_raw(h.b)))
    }

    #[inline(always)]
    pub(crate) fn head_name(&self, v: V) -> NameId {
        let n = self.node(v);
        debug_assert!(matches!(n.kind, VT::Const(_) | VT::Unfold));
        NameId::from_raw(self.node(spine_head(v, n)).a)
    }

    #[inline(always)]
    pub(crate) fn is_head(&self, s: S) -> bool {
        !is_spine(self.node(s))
    }

    #[inline(always)]
    pub(crate) fn has_free_bvar(&self, v: V) -> bool {
        self.node(v).flags & HAS_BVAR != 0
    }

    #[inline(always)]
    pub(crate) fn lsub(&self, l: LsubId) -> LevelSub {
        *at(&self.lsubs, l.index())
    }

    #[inline(always)]
    pub(crate) fn step(&self, v: V) -> Option<V> {
        let s = self.node(v).step;
        (s != 0).then_some(VId(s))
    }

    #[inline(always)]
    pub(crate) fn whnf(&self, v: V) -> Option<V> {
        let w = self.node(v).whnf;
        (w != 0).then_some(VId(w))
    }

    #[inline(always)]
    pub(crate) fn set_whnf(&mut self, v: V, r: V) {
        self.memo_node(v).whnf = r.0;
    }

    #[inline(always)]
    fn type_memo(&self, v: V) -> Option<TypeMemo> {
        self.node(v)
            .ty
            .checked_sub(1)
            .map(|i| self.types[i as usize])
    }

    pub(crate) fn ty(&self, v: V) -> Option<Type> {
        Some(match self.type_memo(v)? {
            TypeMemo::Conversion(ty) => ty,
            TypeMemo::Synthesized(cached) => Type::Known(cached.result),
        })
    }

    pub(crate) fn synthesized_type(&self, v: V) -> Option<CachedType> {
        match self.type_memo(v)? {
            TypeMemo::Synthesized(cached) => Some(cached),
            TypeMemo::Conversion(_) => None,
        }
    }

    #[inline(always)]
    pub(crate) fn fibre(&self, ty: V) -> Option<Fibre> {
        match self.node(ty).flags & (PROOF_FIBRE | DATA_FIBRE) {
            PROOF_FIBRE => Some(Fibre::Proof),
            DATA_FIBRE => Some(Fibre::Data),
            _ => None,
        }
    }

    pub(crate) fn set_fibre(&mut self, ty: V, fibre: Fibre) {
        self.memo_node(ty).flags |= match fibre {
            Fibre::Proof => PROOF_FIBRE,
            Fibre::Data => DATA_FIBRE,
        };
    }

    pub(crate) fn set_ty(&mut self, v: V, ty: Type) {
        self.set_type_memo(v, TypeMemo::Conversion(ty));
    }

    pub(crate) fn set_synthesized_type(&mut self, v: V, cached: CachedType) {
        self.set_type_memo(v, TypeMemo::Synthesized(cached));
    }

    fn set_type_memo(&mut self, v: V, ty: TypeMemo) {
        if let Some(i) = self.node(v).ty.checked_sub(1) {
            self.types[i as usize] = ty;
            return;
        }
        self.types.push(ty);
        self.memo_node(v).ty = next_id(self.types.len());
    }

    #[inline(always)]
    pub(crate) fn set_step(&mut self, v: V, r: V) {
        let n = self.memo_node(v);
        if n.step == 0 {
            n.step = r.0;
        }
    }

    #[inline]
    pub fn digest(&mut self, v: V) -> u64 {
        let k = self.keys.get(v.index()).copied().unwrap_or(0);
        if k & KEY_PRESENT != 0 {
            return k;
        }
        let k = seal(self.compute_key(v));
        if self.keys.len() <= v.index() {
            self.keys.resize(v.index() + 1, 0);
        }
        self.keys[v.index()] = k;
        k
    }

    #[inline]
    pub fn is_closed(&mut self, v: V) -> bool {
        self.digest(v) & 1 == 1
    }

    fn compute_key(&mut self, v: V) -> (u64, bool) {
        let n = *self.node(v);
        if n.flags & IS_APP != 0 {
            let f = VId(n.a);
            let mut digest = self.digest(f);
            let mut closed = self.is_closed(f);
            for i in self.app_range(&n) {
                let a = self.args[i];
                digest = kmix(digest, self.digest(a));
                closed &= self.is_closed(a);
            }
            return (digest, closed);
        }
        if n.flags & IS_PROJ != 0 {
            let s = VId(n.a);
            return (
                kmix(
                    kmix(self.digest(s), u64::from(n.b)),
                    u64::from(n.loose) | (1 << 60),
                ),
                self.is_closed(s),
            );
        }
        match n.kind {
            VT::Unfold => (
                const_key(
                    KeyTag::Unfold,
                    NameId::from_raw(n.a),
                    LevelsId::from_raw(n.b),
                ),
                true,
            ),
            _ => match self.val(v) {
                Value::Proof { env, term, .. } => {
                    let (e, closed) = self.env_slots_key(env);
                    (
                        kmix(kmix(KeyTag::Proof.u64(), term.raw().into()), e),
                        closed,
                    )
                }
                Value::Rigid { head, .. } => self.head_key(head),
                Value::Lam { binder_type, body } => {
                    let (b, c) = self.closure_key(body);
                    let h = kmix(KeyTag::Lam.u64(), u64::from(binder_type.raw()));
                    (kmix(h, b), c)
                }
                Value::Pi { domain, body } => {
                    let (b, c) = match body {
                        Codomain::Eval(clo) => self.closure_key(clo),
                        Codomain::Abstract { local, ty } => {
                            (kmix(local.raw().into(), ty.raw().into()), false)
                        }
                    };
                    let d = self.digest(domain);
                    (
                        kmix(kmix(KeyTag::Pi.u64(), d), b),
                        c && self.is_closed(domain),
                    )
                }
                Value::Sort { level } => (kmix(KeyTag::Sort.u64(), u64::from(level.raw())), true),
                Value::NatLit { lit } => (kmix(KeyTag::NatLit.u64(), u64::from(lit.raw())), true),
                Value::Unfold { .. } => unreachable!(),
            },
        }
    }

    fn head_key(&mut self, head: RigidHead) -> (u64, bool) {
        match head {
            RigidHead::StrLit(lit) => (kmix(KeyTag::StrLit.u64(), u64::from(lit.raw())), true),
            RigidHead::ByteArrayLit(lit) => {
                (kmix(KeyTag::ByteArrayLit.u64(), u64::from(lit.raw())), true)
            }
            RigidHead::BVar(lvl, ty) => (
                kmix(kmix(KeyTag::BVar.u64(), u64::from(lvl)), self.digest(ty)),
                false,
            ),
            RigidHead::Const(kind, n, ls) => (const_key(VT::Const(kind).tag(), n, ls), true),
        }
    }

    fn env_slots_key(&mut self, env: E) -> (u64, bool) {
        let count = u16::try_from(self.env_len(env)).unwrap_or(u16::MAX);
        let mut d = self.lsub_key(self.env_lsub(env));
        let mut closed = true;
        for i in 0..count {
            if let Some(v) = self.env_lookup(env, i) {
                d = kmix(kmix(d, u64::from(i)), self.digest(v));
                closed &= self.is_closed(v);
            }
        }
        (d, closed)
    }

    fn closure_key(&mut self, clo: Closure) -> (u64, bool) {
        let (e, c) = self.env_slots_key(clo.env);
        (kmix(u64::from(clo.body.raw()), e), c)
    }

    pub fn lsub_key(&self, lsub: Option<LsubId>) -> u64 {
        match lsub {
            None => 1,
            Some(l) => {
                let ls = self.lsub(l);
                kmix(
                    kmix(KeyTag::LevelSub.u64(), u64::from(ls.ks.raw())),
                    u64::from(ls.vs.raw()),
                ) | 1
            }
        }
    }

    #[inline]
    pub(crate) fn env_len(&self, e: E) -> u32 {
        at(&self.envs, e.index()).len
    }

    #[inline]
    pub fn env_lsub(&self, e: E) -> Option<LsubId> {
        at(&self.envs, e.index()).lsub.checked_sub(1).map(LsubId)
    }

    #[inline]
    pub(crate) fn env_cons(&self, e: E) -> Option<(V, E)> {
        let n = at(&self.envs, e.index());
        (n.tag == EnvTag::Cons).then_some((VId(n.a), EnvId(n.b)))
    }

    #[inline]
    pub(crate) fn env_view(&self, e: E) -> EnvView {
        let n = at(&self.envs, e.index());
        match n.tag {
            EnvTag::Nil => EnvView::Nil,
            EnvTag::Cons => EnvView::Cons {
                v: VId(n.a),
                parent: EnvId(n.b),
            },
            EnvTag::Framed => EnvView::Framed {
                mask: n.mask,
                start: n.a as usize,
                cut: u32::from(n.cut),
                rest: (n.b != NO_ENV).then_some(EnvId(n.b)),
            },
        }
    }

    #[inline(always)]
    pub(crate) fn env_slot(&self, i: usize) -> V {
        *at(&self.env_slots, i)
    }

    #[inline(always)]
    pub(crate) fn env_slots_end(&self) -> usize {
        self.env_slots.len()
    }

    #[inline(always)]
    pub(crate) fn push_env_slot(&mut self, v: V) {
        self.env_slots.push(v);
    }

    #[inline(always)]
    pub(crate) fn drop_env_slots(&mut self, from: usize) {
        self.env_slots.truncate(from);
    }

    #[inline(always)]
    pub(crate) fn env_is_pruned(&self, e: E, mask: u64) -> bool {
        let n = at(&self.envs, e.index());
        n.mask & mask == n.mask
    }

    #[inline]
    pub fn env_lookup(&self, env: E, idx: u16) -> Option<V> {
        let mut idx = u32::from(idx);
        let mut n = at(&self.envs, env.index());
        loop {
            match n.tag {
                EnvTag::Cons => {
                    if idx == 0 {
                        return Some(VId(n.a));
                    }
                    idx -= 1;
                }
                EnvTag::Framed => {
                    let cut = u32::from(n.cut);
                    if idx < cut {
                        if (n.mask >> idx) & 1 == 0 {
                            return None;
                        }
                        let below = n.mask & ((1u64 << idx) - 1);
                        return Some(*at(
                            &self.env_slots,
                            n.a as usize + below.count_ones() as usize,
                        ));
                    }
                    if n.b == NO_ENV {
                        return None;
                    }
                    idx -= cut;
                }
                EnvTag::Nil => return None,
            }
            n = at(&self.envs, n.b as usize);
        }
    }

    pub fn ctx_lookup(&self, mut ctx: C, idx: u16) -> Option<V> {
        let mut offset = u32::from(idx);
        while ctx != EMPTY_CTX {
            let n = at(&self.ctxs, ctx.index());
            if offset < n.run {
                return Some(at(&self.ctxs, (ctx.0 - offset) as usize).ty);
            }
            offset -= n.run;
            ctx = n.rest;
        }
        None
    }

    #[inline]
    pub fn has_proj(&self, s: S) -> bool {
        self.node(s).flags & SPINE_PROJ != 0
    }

    #[inline]
    pub fn spine_len(&self, s: S) -> u32 {
        spine_len(self.node(s))
    }

    #[inline]
    fn app_range(&self, n: &VNode) -> Range<usize> {
        let start = n.b as usize;
        let len = if n.flags & SPINE_PROJ == 0 {
            n.d
        } else {
            n.d - self.spine_len(VId(n.a))
        };
        start..start + len as usize
    }

    #[inline]
    pub(crate) fn arg(&self, i: usize) -> V {
        self.args[i]
    }

    pub(crate) fn arguments(&self, s: S) -> Option<&[V]> {
        let n = self.node(s);
        if n.flags & SPINE_PROJ != 0 {
            None
        } else if n.flags & IS_APP != 0 {
            Some(&self.args[self.app_range(n)])
        } else {
            Some(&[])
        }
    }

    pub(crate) fn spine_apps(&self, s: S) -> Option<SpineArgs> {
        self.arguments(s).map(SpineArgs::from_slice)
    }

    pub(crate) fn as_inductive_app(&self, v: V) -> Option<(NameId, LevelsId, SpineArgs)> {
        match self.val(v) {
            Value::Rigid {
                head: RigidHead::Const(ConstKind::Inductive, n, ls),
                spine,
            } => Some((n, ls, self.spine_apps(spine)?)),
            _ => None,
        }
    }

    pub(crate) fn as_ctor_app(&self, v: V) -> Option<(NameId, SpineArgs)> {
        match self.val(v) {
            Value::Rigid {
                head: RigidHead::Const(ConstKind::Ctor, name, _),
                spine,
            } => Some((name, self.spine_apps(spine)?)),
            _ => None,
        }
    }

    fn intern(&mut self, node: VNode) -> V {
        let w0 = node.kind.tag().u64()
            | (u64::from(node.flags) << 8)
            | (u64::from(node.loose) << 16)
            | (u64::from(node.a) << 32);
        let w1 = u64::from(node.b) | (u64::from(node.c) << 32);
        let key = (w0, w1, node.d);
        match self.table.find(key) {
            Ok(v) => v,
            Err(slot) => {
                let id = self.push_node(node);
                self.table.insert_at(slot, key, id);
                id
            }
        }
    }

    fn push_node(&mut self, node: VNode) -> V {
        let id = VId(next_id(self.nodes.len()));
        self.nodes.push(node);
        id
    }

    pub(crate) fn mk_head(&mut self, head: RigidHead, active: bool) -> V {
        let (kind, a, b, flags) = match head {
            RigidHead::StrLit(lit) => (VT::StrLit, lit.raw(), 0, 0),
            RigidHead::ByteArrayLit(lit) => (VT::ByteArrayLit, lit.raw(), 0, 0),
            RigidHead::BVar(lvl, ty) => (VT::BVar, lvl, ty.0, HAS_BVAR),
            RigidHead::Const(kind, n, ls) => (VT::Const(kind), n.raw(), ls.raw(), 0),
        };
        let flags = if active { flags | HEAD_ACTIVE } else { flags };
        self.intern(VNode {
            kind,
            flags,
            a,
            b,
            ..BLANK
        })
    }

    pub(crate) fn mk_unfold_head(&mut self, name: NameId, levels: LevelsId, active: bool) -> V {
        self.intern(VNode {
            kind: VT::Unfold,
            a: name.raw(),
            b: levels.raw(),
            flags: if active { HEAD_ACTIVE } else { 0 },
            ..BLANK
        })
    }

    pub(crate) fn apply_args(&mut self, f: V, args: &[V]) -> V {
        if args.is_empty() {
            return f;
        }
        if let Spine::Apps { fun, args: prefix } = self.spine(f) {
            let mut all = SpineArgs::from_slice(&self.args[prefix]);
            all.extend_from_slice(args);
            return self.intern_app(fun, &all);
        }
        self.intern_app(f, args)
    }

    fn intern_app(&mut self, f: V, args: &[V]) -> V {
        let hash = crate::hash64!(f, args);
        let fl = *self.node(f);
        let len = u32::try_from(spine_len(&fl) as usize + args.len()).expect("spine exceeds u32");
        let entry = self.apps.entry(
            hash,
            |&(_, v)| {
                let n = at(&self.nodes, v.index());
                n.a == f.0 && n.d == len && &self.args[n.b as usize..][..args.len()] == args
            },
            |&(h, _)| h,
        );
        let slot = match entry {
            Entry::Occupied(hit) => return hit.get().1,
            Entry::Vacant(slot) => slot,
        };
        let mut flags = fl.flags & SPINE_FLAGS;
        if args
            .iter()
            .any(|v| at(&self.nodes, v.index()).flags & HAS_BVAR != 0)
        {
            flags |= HAS_BVAR;
        }
        let start = u32::try_from(self.args.len()).expect("argument store exceeds u32");
        self.args.extend_from_slice(args);
        let id = VId(next_id(self.nodes.len()));
        self.nodes.push(VNode {
            kind: fl.kind,
            flags: flags | IS_APP,
            a: f.0,
            b: start,
            c: spine_head(f, &fl).0,
            d: len,
            ..BLANK
        });
        slot.insert((hash, id));
        id
    }

    pub(crate) fn proj(&mut self, s: S, ty_name: NameId, idx: u16) -> V {
        let sl = *self.node(s);
        self.intern(VNode {
            kind: sl.kind,
            flags: SPINE_PROJ | IS_PROJ | (sl.flags & SPINE_FLAGS),
            loose: idx,
            a: s.0,
            b: ty_name.raw(),
            c: spine_head(s, &sl).0,
            d: spine_len(&sl) + 1,
            ..BLANK
        })
    }

    pub(crate) fn mk_proof(&mut self, proposition: V, env: E, term: ExprId) -> V {
        self.intern(VNode {
            kind: VT::Proof,
            a: proposition.0,
            b: env.0,
            c: term.raw(),
            ..BLANK
        })
    }

    pub(crate) fn mk_lam(&mut self, binder_type: ExprId, body: Closure) -> V {
        self.intern(VNode {
            kind: VT::Lam,
            a: body.env.0,
            b: binder_type.raw(),
            c: body.body.raw(),
            ..BLANK
        })
    }

    pub(crate) fn mk_pi(&mut self, domain: V, body: Closure) -> V {
        self.intern(VNode {
            kind: VT::Pi,
            a: domain.0,
            b: body.env.0,
            c: body.body.raw(),
            ..BLANK
        })
    }

    pub(crate) fn fresh_local(&mut self, domain: V) -> V {
        self.push_node(VNode {
            kind: VT::BVar,
            flags: HAS_BVAR,
            a: !next_id(self.nodes.len()),
            b: domain.0,
            ..BLANK
        })
    }

    pub(crate) fn abstract_pi(&mut self, local: V, ty: V) -> V {
        self.intern(VNode {
            kind: VT::Pi,
            a: self.node(local).b,
            c: ty.0,
            d: local.0,
            ..BLANK
        })
    }

    pub(crate) fn mk_sort(&mut self, level: LevelId) -> V {
        self.intern(VNode {
            kind: VT::Sort,
            a: level.raw(),
            ..BLANK
        })
    }

    pub(crate) fn mk_natlit(&mut self, lit: BigId) -> V {
        self.intern(VNode {
            kind: VT::NatLit,
            a: lit.raw(),
            ..BLANK
        })
    }

    pub(crate) fn new_lsub(&mut self, ks: LevelsId, vs: LevelsId) -> LsubId {
        let id = LsubId(next_id(self.lsubs.len()));
        self.lsubs.push(LevelSub { ks, vs });
        id
    }

    pub(crate) fn env_nil(&mut self, lsub: Option<LsubId>) -> E {
        let Some(l) = lsub else {
            return EMPTY_ENV;
        };
        match self.nils.find(l) {
            Ok(e) => e,
            Err(slot) => {
                let id = EnvId(next_id(self.envs.len()));
                self.envs.push(EnvNode {
                    lsub: lsub_code(lsub),
                    ..NIL_ENV_NODE
                });
                self.nils.insert_at(slot, l, id);
                id
            }
        }
    }

    #[inline(always)]
    pub(crate) fn env_push(&mut self, parent: E, v: V) -> E {
        match self.env_table.find((parent, v)) {
            Ok(e) => e,
            Err(slot) => self.env_new(slot, parent, v),
        }
    }

    #[inline(never)]
    fn env_new(&mut self, slot: (usize, u8), parent: E, v: V) -> E {
        let p = *at(&self.envs, parent.index());
        let id = EnvId(next_id(self.envs.len()));
        self.envs.push(EnvNode {
            mask: (p.mask << 1) | (p.mask & FAR) | 1,
            a: v.0,
            b: parent.0,
            len: p.len + 1,
            lsub: p.lsub,
            tag: EnvTag::Cons,
            ..NIL_ENV_NODE
        });
        self.env_table.insert_at(slot, (parent, v), id);
        id
    }

    pub(crate) fn intern_frame(
        &mut self,
        slots_hash: u64,
        near: u64,
        start: usize,
        cut: u32,
        rest: Option<E>,
        lsub: Option<LsubId>,
    ) -> (E, bool) {
        let mut hash = near.wrapping_mul(GOLDEN).wrapping_add(slots_hash);
        let (mask, cut, len) = match rest {
            Some(r) => {
                hash = (hash.rotate_left(29) ^ u64::from(r.0))
                    .wrapping_mul(GOLDEN)
                    .wrapping_add(u64::from(cut));
                (near | FAR, cut, cut + self.env_len(r))
            }
            None => (near, NEAR, 64 - near.leading_zeros()),
        };
        let count = (near & !FAR).count_ones() as usize;
        let found = self.frames.find(hash);
        if let Ok(e) = found {
            let n = at(&self.envs, e.index());
            let old = n.a as usize;
            if n.tag == EnvTag::Framed
                && n.mask == mask
                && u32::from(n.cut) == cut
                && n.b == rest.map_or(NO_ENV, |r| r.0)
                && n.lsub == lsub_code(lsub)
                && self.env_slots[old..old + count] == self.env_slots[start..start + count]
            {
                return (e, false);
            }
        }
        let id = EnvId(next_id(self.envs.len()));
        self.envs.push(EnvNode {
            mask,
            a: u32::try_from(start).expect("env slot store exceeds u32"),
            b: rest.map_or(NO_ENV, |r| r.0),
            len,
            lsub: lsub_code(lsub),
            tag: EnvTag::Framed,
            cut: u8::try_from(cut).expect("a frame spans at most 63 positions"),
        });
        if let Err(vacant) = found {
            self.frames.insert_at(vacant, hash, id);
        }
        (id, true)
    }

    pub(crate) fn ctx_extend(&mut self, parent: C, ty: V) -> C {
        let id = CtxId(next_id(self.ctxs.len()));
        let (run, rest) = if parent.0 + 1 == id.0 {
            let prev = at(&self.ctxs, parent.index());
            (prev.run + 1, prev.rest)
        } else {
            (1, parent)
        };
        self.ctxs.push(CtxNode { ty, run, rest });
        id
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::id::ZERO;

    #[test]
    fn extending_sparse_environment_keeps_far_dependencies() {
        let mut vals = Vals::new();
        let v = vals.mk_sort(ZERO);
        vals.push_env_slot(v);
        let (env, _) = vals.intern_frame(u64::from(v.raw()), 1 << 62, 0, NEAR, None, None);
        let env = vals.env_push(env, v);
        let env = vals.env_push(env, v);
        assert!(vals.env_is_pruned(env, FAR | 3));
        assert!(!vals.env_is_pruned(env, 3));
    }
}
