use super::Parser;
use crate::checker::env::{ConstructorData, Declar, DeclarInfo, InductiveData, ReducibilityHint};
use crate::config::AxiomDecision;
use crate::outcome::decline;
use crate::term::expr::{Expr, ExprNode};
use crate::term::id::{BigId, LevelsId};
use crate::term::level::Level;
use crate::term::name::{Name, NameDisplay};
use serde::Deserialize;
use std::borrow::Cow;
use std::error::Error;
use std::sync::Arc;

#[derive(Deserialize)]
pub(super) struct Record<'a> {
    #[serde(
        rename = "ie",
        alias = "il",
        alias = "in",
        alias = "Ie",
        alias = "Il",
        alias = "In"
    )]
    pub index: Option<u32>,
    #[serde(flatten)]
    pub value: Value<'a>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub(super) enum Value<'a> {
    Meta(FileMeta),
    Str {
        pre: u32,
        str: Cow<'a, str>,
    },
    Num {
        pre: u32,
        i: u32,
    },
    Succ(u32),
    Max([u32; 2]),
    Imax([u32; 2]),
    Param(u32),
    NatVal(String),
    StrVal(String),
    Mdata {
        #[serde(rename = "expr")]
        _expr: u32,
        #[serde(rename = "data")]
        _data: serde::de::IgnoredAny,
    },
    LetE {
        r#type: u32,
        value: u32,
        body: u32,
        nondep: bool,
    },
    Const {
        name: u32,
        us: Vec<u32>,
    },
    App {
        r#fn: u32,
        arg: u32,
    },
    ForallE(Binder),
    Lam(Binder),
    Proj {
        type_name: u32,
        idx: u16,
        r#struct: u32,
    },
    Sort(u32),
    Bvar(u16),
    Axiom {
        name: u32,
        level_params: Vec<u32>,
        r#type: u32,
        is_unsafe: bool,
    },
    Thm {
        name: u32,
        level_params: Vec<u32>,
        r#type: u32,
        value: u32,
    },
    Def {
        name: u32,
        level_params: Vec<u32>,
        r#type: u32,
        value: u32,
        hints: ReducibilityHint,
        safety: Safety,
    },
    Opaque {
        name: u32,
        level_params: Vec<u32>,
        r#type: u32,
        value: u32,
        is_unsafe: bool,
    },
    Quot {
        name: u32,
    },
    Inductive {
        types: Vec<IndInfo>,
        ctors: Vec<Constructor>,
    },
}

#[derive(Deserialize)]
pub(super) struct Binder {
    pub r#type: u32,
    pub body: u32,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum Safety {
    Safe,
    Unsafe,
    Partial,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct IndInfo {
    name: u32,
    #[serde(rename = "levelParams")]
    uparams: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    ctors: Vec<u32>,
    num_params: u16,
    is_unsafe: bool,
}

#[derive(Deserialize)]
pub(super) struct Constructor {
    name: u32,
    #[serde(rename = "type")]
    ty: u32,
}

#[derive(Deserialize)]
pub(super) struct FileMeta {
    #[serde(rename = "lean")]
    _lean: LeanMeta,
    #[serde(rename = "exporter")]
    _exporter: ExporterMeta,
    format: FormatMeta,
}

#[derive(Deserialize)]
struct LeanMeta {
    #[serde(rename = "version")]
    _version: String,
    #[serde(rename = "githash")]
    _githash: String,
}

#[derive(Deserialize)]
struct ExporterMeta {
    #[serde(rename = "name")]
    _name: String,
    #[serde(rename = "version")]
    _version: String,
}

#[derive(Deserialize)]
struct FormatMeta {
    version: String,
}

fn check_semver(meta: &FileMeta) -> Result<(), Box<dyn Error>> {
    const MIN_SEMVER: semver::Version = semver::Version::new(3, 1, 0);
    const MAX_SEMVER: semver::Version = semver::Version::new(3, 2, 0);
    let export_file_semver = semver::Version::parse(&meta.format.version)?;
    if export_file_semver < MIN_SEMVER {
        decline(format!(
            "export format version is less than the minimum supported version. Found {export_file_semver}, but min supported is {MIN_SEMVER}"
        ))
    } else if export_file_semver >= MAX_SEMVER {
        decline(format!(
            "export format version is greater than the maximum supported version. Found {export_file_semver}, but max (exclusive) supported is {MAX_SEMVER}"
        ))
    } else {
        Ok(())
    }
}

impl Parser {
    fn info(&mut self, name: u32, ty: u32, params: &[u32]) -> DeclarInfo {
        DeclarInfo {
            name: self.get_name(name),
            ty: self.get_expr(ty),
            uparams: self.get_uparams(params),
        }
    }

    pub(super) fn apply(
        &mut self,
        Record { index, value }: Record<'_>,
    ) -> Result<(), Box<dyn Error>> {
        use Value::{
            App, Axiom, Bvar, Const, Def, ForallE, Imax, Inductive, Lam, LetE, Max, Mdata, Meta,
            NatVal, Num, Opaque, Param, Proj, Quot, Sort, Str, StrVal, Succ, Thm,
        };
        let idx = || index.ok_or("missing export index");
        match value {
            Meta(meta) => check_semver(&meta)?,
            Str { pre, str } => {
                let name = Name::Str(self.get_name(pre), self.intern_str(&str));
                self.push_name(idx()?, name);
            }
            Num { pre, i } => self.push_name(idx()?, Name::Num(self.get_name(pre), i.into())),
            Succ(l) => self.push_level(idx()?, Level::Succ(self.get_level(l))),
            Max([l, r]) => {
                self.push_level(idx()?, Level::Max(self.get_level(l), self.get_level(r)));
            }
            Imax([l, r]) => {
                self.push_level(idx()?, Level::IMax(self.get_level(l), self.get_level(r)));
            }
            Param(n) => self.push_level(idx()?, Level::Param(self.get_name(n))),
            Sort(l) => self.push_expr(
                idx()?,
                ExprNode::leaf(Expr::Sort {
                    level: self.get_level(l),
                }),
            ),
            NatVal(digits) => {
                let big_uint = digits
                    .parse()
                    .map_err(|e| format!("invalid BigUint decimal string: {e}"))?;
                if !self.config.nat_extension {
                    return decline(
                        "Nat lit extension disallowed by checker execution config, but export file contains a nat literal",
                    );
                }
                let lit = BigId::new(self.terms.bignums.intern(big_uint), false);
                self.push_expr(idx()?, ExprNode::leaf(Expr::NatLit { lit }));
            }
            StrVal(s) => {
                if !self.config.string_extension {
                    return decline(
                        "String lit extension disallowed by checker execution config, but export file contains a string literal",
                    );
                }
                let lit = self.intern_str(&s);
                self.push_expr(idx()?, ExprNode::leaf(Expr::StringLit { lit }));
            }
            Mdata { .. } => return decline("Expr.mdata is not supported"),
            Const { name, us } => {
                let name = self.get_name(name);
                let levels = self.get_levels(&us);
                self.push_expr(idx()?, ExprNode::leaf(Expr::Const { name, levels }));
            }
            App { r#fn, arg } => self.binary(idx()?, r#fn, arg, ExprNode::app),
            Lam(b) => self.binary(idx()?, b.r#type, b.body, ExprNode::lambda),
            ForallE(b) => self.binary(idx()?, b.r#type, b.body, ExprNode::pi),
            Bvar(u16::MAX) => return decline("bvar index exceeds implementation limit"),
            Bvar(i) => self.push_expr(idx()?, ExprNode::var(i)),
            LetE {
                r#type,
                value,
                body,
                nondep,
            } => {
                let ty = self.get_expr(r#type);
                let val = self.get_expr(value);
                let body = self.get_expr(body);
                let node = ExprNode::let_(
                    ty,
                    &self.node(ty),
                    val,
                    &self.node(val),
                    body,
                    &self.node(body),
                    nondep,
                );
                self.push_expr(idx()?, node);
            }
            Proj {
                type_name,
                idx: field,
                r#struct,
            } => {
                let s = self.get_expr(r#struct);
                self.push_expr(
                    idx()?,
                    ExprNode::proj(self.get_name(type_name), field, s, &self.node(s)),
                );
            }
            Axiom {
                is_unsafe: true, ..
            }
            | Opaque {
                is_unsafe: true, ..
            } => return decline("unsafe declarations are not supported"),
            Axiom {
                name,
                r#type,
                level_params,
                ..
            } => {
                let info = self.info(name, r#type, &level_params);
                let name = info.name;
                let axiom = Declar::Axiom { info };
                let name_string = NameDisplay {
                    src: &self.terms,
                    name,
                }
                .to_string();
                match self.config.axiom_policy.decision(&name_string) {
                    AxiomDecision::Allow | AxiomDecision::Warn => self.add_declar(name, axiom),
                    AxiomDecision::Reject => {
                        return Err(format!(
                            "export file declares disallowed axiom {name_string:?}"
                        )
                        .into());
                    }
                }
            }
            Def {
                safety: Safety::Unsafe | Safety::Partial,
                ..
            } => return decline("unsafe and partial definitions are not supported"),
            Def {
                name,
                level_params,
                r#type,
                value,
                hints,
                ..
            } => {
                let info = self.info(name, r#type, &level_params);
                let val = self.get_expr(value);
                self.add_declar(
                    info.name,
                    Declar::Definition {
                        info,
                        val,
                        hint: hints,
                    },
                );
            }
            Thm {
                name,
                level_params,
                r#type,
                value,
            } => {
                let info = self.info(name, r#type, &level_params);
                let val = self.get_expr(value);
                self.add_declar(info.name, Declar::Theorem { info, val });
            }
            Opaque {
                name,
                level_params,
                r#type,
                value,
                ..
            } => {
                let info = self.info(name, r#type, &level_params);
                let val = self.get_expr(value);
                self.add_declar(info.name, Declar::Opaque { info, val });
            }
            Quot { name } => {
                let name = self.get_name(name);
                let info = DeclarInfo {
                    name,
                    uparams: self.get_uparams(&[]),
                    ty: self.quot_type,
                };
                self.add_declar(name, Declar::Quot { info });
            }
            Inductive { types, ctors } => self.inductive(types, &ctors)?,
        }
        Ok(())
    }

    fn inductive(
        &mut self,
        ind_vals: Vec<IndInfo>,
        ctor_vals: &[Constructor],
    ) -> Result<(), Box<dyn Error>> {
        let block_start = self.declars.len();
        let block_size = ind_vals.len() + ind_vals.iter().map(|ind| ind.ctors.len()).sum::<usize>();
        let num_params = ind_vals.first().map_or(0, |ind| ind.num_params);
        let uparams = match ind_vals.first() {
            Some(ind) => self.get_uparams(&ind.uparams),
            None => LevelsId::new(self.terms.lists.intern_ref(&[][..]), false),
        };
        let all_ind_names: Arc<[_]> = Arc::from(
            ind_vals
                .iter()
                .map(|ind| self.get_name(ind.name))
                .collect::<Vec<_>>(),
        );
        let mut constructors = Vec::new();
        for ind in ind_vals {
            if ind.is_unsafe {
                return decline("unsafe declarations are not supported");
            }
            let name = self.get_name(ind.name);
            let ty = self.get_expr(ind.ty);
            let all_ctor_names: Arc<[_]> = Arc::from(self.get_names(&ind.ctors));
            self.mutual_block_sizes
                .insert(name, (block_start, block_size));
            self.add_declar(
                name,
                Declar::Inductive(InductiveData {
                    sort: None,
                    is_data: false,
                    info: DeclarInfo { name, uparams, ty },
                    is_recursive: false,
                    is_nested: false,
                    num_params,
                    num_indices: 0,
                    all_ind_names: all_ind_names.clone(),
                    all_ctor_names,
                }),
            );
            for (idx, ctor_name) in ind.ctors.into_iter().enumerate() {
                let ctor = ctor_vals
                    .iter()
                    .find(|ctor| ctor.name == ctor_name)
                    .ok_or("missing constructor specification")?;
                let ctor_name = self.get_name(ctor_name);
                let ty = self.get_expr(ctor.ty);
                constructors.push(ConstructorData {
                    info: DeclarInfo {
                        name: ctor_name,
                        uparams,
                        ty,
                    },
                    inductive_name: name,
                    ctor_idx: u16::try_from(idx).expect("too many constructors"),
                    num_params,
                    num_fields: 0,
                });
            }
        }
        for ctor in constructors {
            self.add_declar(ctor.info.name, Declar::Constructor(ctor));
        }
        Ok(())
    }
}
