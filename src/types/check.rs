//! The type checker — YOUR file.  \[student\]  (Milestone M5, growing after)
//!
//! [`check_expr`](Checker::check_expr) is to the typing rules what `eval_expr`
//! is to the evaluation rules: one arm per rule, over the same `Expr`. It is
//! **bidirectional**. With an `expected` type the arm *checks* `e` against it
//! (the mode a lambda needs, where the parameter types come from the expected
//! function type); with `None` it *infers* the type from `e` alone. Either way
//! it returns `e`'s type and records it with [`Checker::record`].
//!
//! Every arm is a milestone-tagged hole. The checker arrives at M5 with the
//! expression language of M1–M4; each later milestone's forms get their typing
//! rules when the milestone lands. To list a milestone's holes:
//!
//! ```text
//! grep -rn 'todo_m5!' src
//! ```
//!
//! Where a rule needs two types to agree, call [`Checker::unify`] rather than
//! comparing with `==`: an unannotated `let`, a lambda parameter, an empty
//! list, or `deref` of a not-yet-known reference gets a
//! [`TyKind::Meta`](crate::ast::TyKind::Meta), and the same `unify` call that
//! compares two known types solves it.
//!
//! A few choices the checker makes cannot be recovered at run time, so it hands
//! them to the evaluator through `Checker::record_conversion`, keyed by an
//! expression's span: the `from` a `?` converts through when the error types
//! differ, and the impl chosen when a method call's receiver leaves it
//! ambiguous (both M8). Record at the same span the evaluator looks up, or the
//! choice is silently lost.

use super::{Checker, Ctx, TyError};
use crate::{
    ast::{
        Arm, BinOp, Decl, Expr, Lit, Name, Pattern, QArg, Rel, Rule, Span, Stmt, Term, Ty, TyKind,
        UnOp,
    },
    relations::check::check_generators,
    types::{check::exhaustive::covers, HashMap, TraitRef, MAX_NESTING},
};

use exhaustive::{Con, Pat, Signature};

impl Checker {
    /// The type of `e` in context `ctx`, checked against `expected` when one
    /// is given. Records the result at `e`'s span.
    pub fn check_expr(
        &mut self,
        e: &Expr,
        ctx: &Ctx,
        expected: Option<&Ty>,
    ) -> Result<Ty, TyError> {
        if self.depth >= MAX_NESTING {
            return Err(TyError::TooDeep {
                limit: MAX_NESTING,
                span: e.span(),
            });
        }
        self.depth += 1;
        let result = (|| match e {
            // ---- M5: the checker over M1–M4's expressions ----
            Expr::Lit(lit, _span) => Ok(match *lit {
                Lit::Int(_) => Ty::int(),
                Lit::Bool(_) => Ty::bool(),
                Lit::Str(_) => Ty::str(),
                Lit::Unit => Ty::unit(),
            }),
            Expr::Var(name, span) => {
                let optional = ctx.lookup(name);

                if let Some(optional_value) = optional {
                    let optional_value = self.resolve(&optional_value);
                    self.record(*span, optional_value.clone());
                    Ok(optional_value)
                } else {
                    let native = self.native_fn_type(name, *span);
                    if let Some(native_value) = native {
                        self.record(*span, native_value.clone());
                        Ok(native_value)
                    } else {
                        let global = self.global_type(name);
                        if let Some(global_value) = global {
                            global_value
                        } else {
                            let decl = self.decl(name).cloned();
                            if let Some(decl_value) = decl {
                                match decl_value {
                                    Decl::Fn(gen, params, val, _expr) => {
                                        let mut replacements = HashMap::new();
                                        for p in gen.clone().params {
                                            let meta = self.fresh_meta();
                                            if let Some(bound) = &p.bound {
                                                let bound = TraitRef {
                                                    args: bound
                                                        .args
                                                        .iter()
                                                        .map(|t| t.substitute(&replacements))
                                                        .collect(),
                                                    ..bound.clone()
                                                };
                                                self.require_trait(bound, meta.clone(), *span);
                                            }
                                            replacements.insert(p.name, meta);
                                        }
                                        let ret = Ty::func(
                                            (*params)
                                                .iter()
                                                .map(|p| p.ty.substitute(&replacements).clone())
                                                .collect(),
                                            val.clone().substitute(&replacements),
                                        );
                                        self.record(*span, ret.clone());
                                        Ok(ret)
                                    }
                                    Decl::Relation(_) => Err(TyError::RelationNotAValue {
                                        name: name.clone(),
                                        span: *span,
                                    }),
                                    _ => panic!(),
                                }
                            } else {
                                if self.in_dead_code(*span) {
                                    return Ok(self.fresh_meta());
                                }
                                Err(TyError::UnboundVariable {
                                    name: name.clone(),
                                    span: *span,
                                })
                            }
                        }
                    }
                }
            }
            Expr::Unary(un_op, expr, span) => match *un_op {
                UnOp::Neg => {
                    let val1 = self.check_expr(expr, ctx, Some(&Ty::int()))?;
                    self.unify(&val1, &Ty::int(), *span)?;
                    self.record(*span, Ty::int());
                    Ok(Ty::int())
                }
                UnOp::Not => {
                    let val1 = self.check_expr(expr, ctx, Some(&Ty::bool()))?;
                    self.unify(&val1, &Ty::bool(), *span)?;
                    self.record(*span, Ty::bool());
                    Ok(Ty::bool())
                }
                UnOp::Ref => {
                    let val;
                    if expected.clone().is_some() {
                        match expected.unwrap().kind {
                            TyKind::Ref(ref r) => {
                                val = Ty::reference(self.check_expr(expr, ctx, Some(r))?);
                                self.unify(&val, expected.unwrap(), *span)?;
                            }
                            _ => {
                                val = Ty::reference(self.check_expr(expr, ctx, None)?);
                            }
                        }
                    } else {
                        val = Ty::reference(self.check_expr(expr, ctx, None)?);
                    }

                    self.record(*span, val.clone());
                    Ok(val)
                }

                UnOp::Deref => {
                    let mut val = self.check_expr(expr, ctx, None)?;
                    val = self.resolve(&val);
                    match val.kind {
                        TyKind::Ref(r) => {
                            self.record(*span, r.as_ref().clone());
                            Ok(r.as_ref().clone())
                        }
                        ty => Err(TyError::Mismatch {
                            expected: Ty::reference(self.fresh_meta()),
                            found: Ty::from(ty),
                            span: *span,
                        }),
                    }
                }
            },
            Expr::Binary(bin_op, expr1, expr2, span) => match *bin_op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                    let val1 = self.check_expr(expr1, ctx, Some(&Ty::int()))?;
                    let val2 = self.check_expr(expr2, ctx, Some(&Ty::int()))?;
                    self.unify(&val1, &Ty::int(), *span)?;
                    self.unify(&val2, &Ty::int(), *span)?;
                    self.record(*span, Ty::int());
                    Ok(Ty::int())
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    let val1 = self.check_expr(expr1, ctx, Some(&Ty::int()))?;
                    let val2 = self.check_expr(expr2, ctx, Some(&Ty::int()))?;
                    self.unify(&val1, &Ty::int(), *span)?;
                    self.unify(&val2, &Ty::int(), *span)?;
                    self.record(*span, Ty::bool());
                    Ok(Ty::bool())
                }
                BinOp::Eq | BinOp::Ne => {
                    let val1 = self.check_expr(expr1, ctx, Option::None)?;
                    let val2 = self.check_expr(expr2, ctx, Option::None)?;
                    self.unify(&val1, &val2, *span)?;
                    self.require_bound("Eq".to_string(), val1, *span);
                    self.record(*span, Ty::bool());
                    Ok(Ty::bool())
                }
                BinOp::And | BinOp::Or => {
                    let val1 = self.check_expr(expr1, ctx, Some(&Ty::bool()))?;
                    let val2 = self.check_expr(expr2, ctx, Some(&Ty::bool()))?;
                    self.unify(&val1, &Ty::bool(), *span)?;
                    self.unify(&val2, &Ty::bool(), *span)?;
                    self.record(*span, Ty::bool());
                    Ok(Ty::bool())
                }
                BinOp::Concat => {
                    let raw1 = self.check_expr(expr1, ctx, Option::None)?;
                    let val1 = self.resolve(&raw1);
                    let raw2 = self.check_expr(expr2, ctx, Option::None)?;
                    let val2 = self.resolve(&raw2);
                    match val1.clone().kind {
                        TyKind::List(_) => (),
                        TyKind::Str => (),
                        TyKind::Meta(_) => {
                            return self.undetermined(*span);
                        }
                        _ => {
                            return Err(TyError::Mismatch {
                                expected: Ty::str(),
                                found: val1,
                                span: expr1.span(),
                            });
                        }
                    }
                    match val2.clone().kind {
                        TyKind::List(_) => (),
                        TyKind::Str => (),
                        TyKind::Meta(_) => {
                            return self.undetermined(*span);
                        }
                        _ => {
                            return Err(TyError::Mismatch {
                                expected: Ty::str(),
                                found: val2,
                                span: expr2.span(),
                            });
                        }
                    }
                    self.unify(&val1, &val2, *span)?;
                    self.record(*span, val1.clone());
                    Ok(val1)
                }
                BinOp::Cons => {
                    let val2 = self.check_expr(expr2, ctx, None)?;
                    let val2 = self.resolve(&val2);
                    let element = match val2.clone().kind {
                        TyKind::List(element) => element.as_ref().clone(),
                        TyKind::Meta(_) => {
                            let element = self.fresh_meta();
                            let list = Ty::list(element.clone());
                            self.unify(&val2, &list, expr2.span())?;
                            element
                        }
                        _ => {
                            return Err(TyError::Mismatch {
                                expected: Ty::list(self.fresh_meta()),
                                found: val2,
                                span: expr2.span(),
                            });
                        }
                    };
                    let val1 = self.check_expr(expr1, ctx, Some(&element))?;
                    self.unify(&val1, &element, expr1.span())?;
                    let result = Ty::list(self.resolve(&element));
                    self.record(*span, result.clone());
                    Ok(result)
                }
            },
            Expr::Tuple(vec_expr, span) => {
                if !vec_expr.is_empty() {
                    let vec_val: Vec<_> = (*vec_expr)
                        .iter()
                        .map(|expr| self.check_expr(expr, ctx, None))
                        .collect::<Result<_, _>>()?;
                    self.record(*span, Ty::tuple(vec_val.clone()));
                    Ok(Ty::tuple(vec_val))
                } else {
                    self.record(*span, Ty::tuple(vec![]));
                    Ok(Ty::tuple(vec![]))
                }
            }
            Expr::List(vec_expr, span) => {
                let vec_val: Vec<_> = (*vec_expr)
                    .iter()
                    .map(|expr| self.check_expr(expr, ctx, None))
                    .collect::<Result<_, _>>()?;
                if !vec_val.is_empty() {
                    let prev_val = vec_val[0].clone();
                    for val in vec_val.clone() {
                        self.unify(&val, &prev_val, *span)?;
                    }
                    self.record(*span, vec_val[0].clone());
                    Ok(Ty::list(vec_val[0].clone()))
                } else {
                    let ty: Ty = Ty::list(self.fresh_meta());
                    self.record(*span, ty.clone());
                    Ok(ty)
                }
            }
            Expr::Proj(expr, index, span) => {
                let mut val = self.check_expr(expr, ctx, Option::None)?;
                val = self.resolve(&val);
                match val.kind {
                    TyKind::Tuple(val_vec) => {
                        if val_vec.len() <= *index as usize {
                            return Err(TyError::NoSuchComponent {
                                index: *index,
                                arity: val_vec.len(),
                                span: *span,
                            });
                        }
                        self.record(*span, val_vec[*index as usize].clone());
                        Ok(val_vec[*index as usize].clone())
                    }
                    TyKind::Meta(id) => {
                        if self.in_dead_code(*span) {
                            return Ok(self.fresh_meta());
                        }
                        Err(TyError::NotATuple {
                            index: *index,
                            found: Ty::meta(id),
                            span: *span,
                        })
                    }
                    ty => Err(TyError::NotATuple {
                        index: *index,
                        found: Ty::from(ty),
                        span: *span,
                    }),
                }
            }
            Expr::Block(vec_stmt, expr, span) => {
                let mut cx = ctx.clone();
                let mut leaves = false;
                for stmt in vec_stmt.clone() {
                    // T-Let / T-Seq: check the statement, extending `cx` for a `let`.
                    // `e` is the statement's expression or the `let`'s initializer,
                    // `at` is the statement's span.
                    let (e, at) = match stmt {
                        Stmt::Let(name, val, expr, span) => {
                            let ann = val
                                .as_ref()
                                .map(|v| self.annotation(v, ctx, span))
                                .transpose()?;
                            let inferred = self.check_expr(&expr, &cx, ann.as_ref())?;
                            if let Some(a) = ann.clone() {
                                self.unify(&inferred, &a, span)?;
                            }
                            cx = cx.extend(name, ann.unwrap_or(inferred));
                            (expr, span)
                        }
                        Stmt::Expr(expr) => {
                            self.check_expr(&expr, &cx, None)?;
                            (expr.clone(), expr.span())
                        }
                    };
                    // The first statement that leaves makes the rest of the block dead;
                    // the call comes before the remaining statements are checked.
                    if !leaves && self.is_diverging(e.span()) {
                        leaves = true;
                        self.dead_after(at, *span);
                    }
                }
                let ty = match expr {
                    Some(e) => self.check_expr(e, &cx, expected)?,
                    None if leaves => self.fresh_meta(), // a block that leaves fits anywhere
                    None => Ty::unit(),
                };
                if expr.as_ref().is_some_and(|e| self.is_diverging(e.span())) {
                    self.record_diverging(*span);
                }
                // Chk-Sub, then record: the end of every arm
                if let Some(exp) = expected {
                    self.unify(&ty, exp, *span)?;
                }
                let ty = self.resolve(&ty);
                self.record(*span, ty.clone());
                Ok(ty)
            }
            Expr::If(expr1, expr2, expr3, span) => {
                // the condition, checked against Bool
                self.check_expr(expr1, ctx, Some(&Ty::bool()))?;
                if self.is_diverging(expr1.span()) {
                    self.dead_after(expr1.span(), *span); // both branches are dead
                }

                // the `then` branch, checked against `expected` when there is an `else`
                // and against `None` when there is not; its type `t` is the `if`'s
                let t = match *expr3 {
                    Some(_) => {
                        let val2 = self.check_expr(expr2, ctx, expected)?;
                        let val3 =
                            self.check_expr(expr3.clone().unwrap().as_ref(), ctx, expected)?;
                        self.unify(&val2, &val3, *span)?;
                        val2
                    }
                    None => self.check_expr(expr2, ctx, Option::None)?,
                };
                match expr3 {
                    Some(e) => {
                        // the `else` branch, against `t`
                        if self.is_diverging(expr2.span()) && self.is_diverging(e.span()) {
                            self.record_diverging(*span); // every path leaves
                        }
                    }
                    None => {
                        match self.unify(&t, &Ty::unit(), *span) {
                            Ok(_) => (),
                            Err(_) => {
                                return Err(TyError::IfWithoutElse {
                                    found: t,
                                    span: *span,
                                })
                            }
                        } /* `t` must unify with (), or it is IfWithoutElse */
                    }
                }
                // Chk-Sub, then record: the end of every arm
                if let Some(exp) = expected {
                    self.unify(exp, &t, *span)?;
                }
                let t = self.resolve(&t);
                self.record(*span, t.clone());
                Ok(t)
            }
            Expr::While(expr1, expr2, span) => {
                let val1 = self.check_expr(expr1, ctx, Some(&Ty::bool()))?;
                self.unify(&val1, &Ty::bool(), *span)?;
                if self.is_diverging(expr1.span()) {
                    self.dead_after(expr1.span(), *span);
                }
                let val2 = self.check_expr(expr2, ctx, Some(&Ty::unit()))?;
                self.unify(&val2, &Ty::unit(), *span)?;
                self.record(*span, Ty::unit());
                Ok(Ty::unit())
            }
            Expr::For(name, expr1, expr2, span) => {
                let element = self.fresh_meta();
                let expected_list = Ty::list(element.clone());
                self.check_expr(expr1, ctx, Some(&expected_list))?;
                if self.is_diverging(expr1.span()) {
                    self.dead_after(expr1.span(), *span);
                }
                let cx = ctx.extend(name.clone(), self.resolve(&element));
                let val2 = self.check_expr(expr2, &cx, Some(&Ty::unit()))?;
                self.unify(&val2, &Ty::unit(), *span)?;
                self.record(*span, Ty::unit());
                Ok(Ty::unit())
            }
            Expr::Assign(expr1, expr2, span) => {
                let inner = self.fresh_meta();
                let expected = Ty::reference(inner.clone());
                let val1 = self.check_expr(expr1, ctx, Some(&expected))?;
                self.unify(&val1, &expected, expr1.span())?;
                let val2 = self.check_expr(expr2, ctx, Some(&inner.clone()))?;
                self.unify(&val2, &inner, expr2.span())?;
                self.record(*span, Ty::unit());
                Ok(Ty::unit())
            }
            Expr::Return(expr, span) => {
                if ctx.ret().is_none() && !ctx.in_lambda() {
                    return Err(TyError::ReturnOutsideFunction { span: *span });
                }
                let ret = ctx.ret().unwrap_or_else(|| self.fresh_meta());
                let val = self.check_expr(expr, ctx, Some(&ret))?;
                self.unify(&val, &ret, *span)?;
                self.diverging.insert(*span);
                let result_ty = self.fresh_meta();
                self.record(*span, result_ty.clone());
                Ok(result_ty)
            }
            Expr::Lambda(params, expr, span) => {
                let expected_ty = expected.map(|expected_ty| self.resolve(expected_ty));
                let expected_fn =
                    expected_ty
                        .as_ref()
                        .and_then(|expected_ty| match &expected_ty.kind {
                            TyKind::Fn(params, ret) => Some((params.as_ref(), ret.as_ref())),
                            _ => None,
                        });
                let lambda_ret = expected_fn
                    .map(|(_, ret)| ret.clone())
                    .unwrap_or_else(|| self.fresh_meta());
                let mut cx = ctx.enter(Some(lambda_ret.clone()), ctx.self_ty());
                let mut param_tys = vec![];
                for (index, param) in params.iter().enumerate() {
                    let expected_param = expected_fn
                        .and_then(|(params, _)| params.get(index))
                        .cloned();
                    let param_type = match param.ty.clone() {
                        Some(t) => self.annotation(&t, &cx, param.span)?,
                        None => expected_param.unwrap_or_else(|| self.fresh_meta()),
                    };
                    cx = cx.extend(param.clone().name, param_type.clone());
                    param_tys.push(param_type);
                }
                match self.check_expr(expr, &cx, Some(&lambda_ret)) {
                    Ok(_) => {}
                    Err(e) => {
                        let resolved = self.resolve(&lambda_ret);
                        if let TyKind::Meta(id) = lambda_ret.kind {
                            if self.try_pinned(id) {
                                if let TyError::Mismatch {
                                    expected, found, ..
                                } = &e
                                {
                                    if self.resolve(expected) == resolved
                                        || self.resolve(found) == resolved
                                    {
                                        return Err(TyError::TryInLambda {
                                            found: resolved.clone(),
                                            span: *span,
                                        });
                                    }
                                }
                            }
                        }
                        return Err(e);
                    }
                }

                let lam_type = Ty::func(param_tys, lambda_ret);
                self.record(*span, lam_type.clone());
                Ok(lam_type)
            }
            Expr::Call(expr, vec_expr, span) => {
                // A hole-free call whose callee names a declared relation (and
                // no local shadows it) is a query in call form: its arguments
                // are checked against the relation's columns and it is `Bool`.
                match expr.as_ref() {
                    Expr::Var(name, _)
                        if ctx.lookup(name).is_none()
                            && matches!(self.decl(name), Some(Decl::Relation(_))) =>
                    {
                        let cols = match self.decl(name) {
                            Some(Decl::Relation(cols)) => cols.clone(),
                            _ => unreachable!(),
                        };
                        if vec_expr.len() != cols.len() {
                            Err(TyError::RelationArity {
                                name: name.clone(),
                                expected: cols.len(),
                                found: vec_expr.len(),
                                span: *span,
                            })
                        } else {
                            for (arg, col) in vec_expr.iter().zip(cols.iter()) {
                                let t = self.check_expr(arg, ctx, Some(col))?;
                                self.unify(&t, col, arg.span())?;
                            }
                            self.record(*span, Ty::bool());
                            Ok(Ty::bool())
                        }
                    }
                    _ => {
                        let (val, bounds) = self.check_callee(expr, ctx)?;

                        match val.clone().kind {
                            TyKind::Fn(params, ret) => {
                                if params.len() != vec_expr.len() {
                                    match expr.as_ref() {
                                        Expr::Var(name, span) => {
                                            return Err(TyError::ArityMismatch {
                                                callee: name.clone(),
                                                expected: params.len(),
                                                found: vec_expr.len(),
                                                span: *span,
                                            });
                                        }
                                        Expr::Lambda(_, _, span) => {
                                            return Err(TyError::ArityMismatch {
                                                callee: "anonymous function".to_string(),
                                                expected: params.len(),
                                                found: vec_expr.len(),
                                                span: *span,
                                            });
                                        }
                                        _ => (),
                                    }
                                }

                                let mut param_tys = vec![];
                                for (param, arg) in params.iter().zip(vec_expr) {
                                    let arg_val = self.check_expr(arg, ctx, Some(param))?;
                                    self.unify(param, &arg_val, arg.span())?;
                                    param_tys.push(param.clone());
                                }
                                self.finish_call(bounds, &param_tys, vec_expr, *span);
                                self.record(*span, ret.as_ref().clone());
                                Ok(ret.as_ref().clone())
                            }
                            TyKind::Meta(_id) => {
                                let mut params = vec![];
                                for _expr in vec_expr {
                                    params.push(self.fresh_meta());
                                }
                                let ret: Ty = self.fresh_meta();
                                let candadite = Ty::func(params.clone(), ret.clone());
                                self.unify(&val, &candadite, *span)?;
                                let mut param_tys = vec![];
                                for (param, arg) in params.clone().iter().zip(vec_expr) {
                                    let arg_val = self.check_expr(arg, ctx, Some(param))?;
                                    self.unify(param, &arg_val, *span)?;
                                    param_tys.push(arg_val);
                                }
                                self.finish_call(bounds, &param_tys, vec_expr, *span);
                                self.record(*span, ret.clone());
                                Ok(ret)
                            }
                            ty => Err(TyError::NotAFunction {
                                found: Ty::from(ty),
                                span: expr.span(),
                            }),
                        }
                    }
                }
            }

            // ---- M6: relations ----
            Expr::Relation(rel, span) => match rel {
                Rel::Add(query) => {
                    let relation = self.relation_cols(ctx, &query.name, *span)?;
                    if query.args.len() != relation.len() {
                        Err(TyError::RelationArity {
                            name: query.name.clone(),
                            expected: relation.len(),
                            found: query.args.len(),
                            span: *span,
                        })
                    } else {
                        let mut vals = vec![];
                        for (arg, relation_spot) in query.args.iter().zip(relation.iter()) {
                            match arg {
                                QArg::Expr(expr) => {
                                    vals.push(self.check_expr(expr, ctx, Some(relation_spot))?)
                                }
                                QArg::Hole(_) => return Err(TyError::HoleInAdd { span: *span }),
                            }
                        }
                        for (val, relation_spot) in vals.iter().zip(relation.iter()) {
                            self.unify(val, relation_spot, *span)?;
                        }
                        self.record(*span, Ty::unit());
                        Ok(Ty::unit())
                    }
                }
                Rel::Clear(name) => match self.decl(name.clone().as_str()) {
                    Some(Decl::Relation(_)) => Ok(Ty::unit()),
                    Some(_) => Err(TyError::NotARelation {
                        name: name.clone(),
                        span: *span,
                    }),
                    None => Err(TyError::UndeclaredRelation {
                        name: name.clone(),
                        span: *span,
                    }),
                },
                Rel::Solutions(query) => {
                    let relation = self.relation_cols(ctx, &query.name, *span)?;
                    if query.args.len() != relation.len() {
                        Err(TyError::RelationArity {
                            name: query.name.clone(),
                            expected: relation.len(),
                            found: query.args.len(),
                            span: *span,
                        })
                    } else {
                        // One element per distinct named hole, first
                        // appearance first; a hole repeated in two columns
                        // must meet them both.
                        let mut hole_ty: HashMap<Name, Ty> = HashMap::new();
                        let mut order: Vec<Name> = Vec::new();
                        for (arg, col) in query.args.iter().zip(relation.iter()) {
                            if let QArg::Hole(Some(name)) = arg {
                                match hole_ty.get(name) {
                                    Some(t) => self.unify(t, col, *span)?,
                                    None => {
                                        hole_ty.insert(name.clone(), col.clone());
                                        order.push(name.clone());
                                    }
                                }
                            }
                        }
                        let ty = if order.is_empty() {
                            Ty::unit()
                        } else if order.len() == 1 {
                            hole_ty.remove(&order[0]).unwrap()
                        } else {
                            Ty::tuple(order.iter().map(|n| hole_ty.remove(n).unwrap()).collect())
                        };
                        self.record(*span, ty.clone());
                        Ok(Ty::list(ty))
                    }
                }
                Rel::Query(query) => {
                    let relation = self.relation_cols(ctx, &query.name, *span)?;
                    if query.args.len() != relation.len() {
                        Err(TyError::RelationArity {
                            name: query.name.clone(),
                            expected: relation.len(),
                            found: query.args.len(),
                            span: *span,
                        })
                    } else {
                        // A hole repeated in two columns must meet them both.
                        let mut hole_ty: HashMap<Name, Ty> = HashMap::new();
                        for (arg, col) in query.args.iter().zip(relation.iter()) {
                            if let QArg::Hole(Some(name)) = arg {
                                match hole_ty.get(name) {
                                    Some(t) => self.unify(t, col, *span)?,
                                    None => {
                                        hole_ty.insert(name.clone(), col.clone());
                                    }
                                }
                            }
                        }
                        self.record(*span, Ty::bool());
                        Ok(Ty::bool())
                    }
                }
            },
            Expr::ForQuery(query, body, span) => {
                let relation = self.relation_cols(ctx, &query.name, *span)?;
                if query.args.len() != relation.len() {
                    Err(TyError::RelationArity {
                        name: query.name.clone(),
                        expected: relation.len(),
                        found: query.args.len(),
                        span: *span,
                    })
                } else {
                    let mut new_ctx = ctx.clone();
                    for (arg, col) in query.args.iter().zip(relation.iter()) {
                        if let QArg::Hole(Some(name)) = arg {
                            new_ctx = new_ctx.extend(name.clone(), col.clone());
                        }
                    }
                    let val = self.check_expr(body, &new_ctx, Some(&Ty::unit()))?;
                    self.unify(&val, &Ty::unit(), *span)?;
                    self.record(*span, Ty::unit());
                    Ok(Ty::unit())
                }
            }

            // ---- M7: algebraic data types ----
            Expr::Ctor(name, args, span) => {
                if args.is_empty() {
                    if let Some(ty) = self.type_receiver(name) {
                        return Ok(Ty::named(name.clone(), vec![ty]));
                    }
                }
                // Ctor looks the name up as the table says, with the wrong-arity report made before any argument is checked.
                let found = self.program.decls.iter().find_map(|(parent, decl)| {
                    if let Decl::Type(generics, variants) = decl {
                        variants
                            .iter()
                            .find(|v| &v.name == name)
                            .map(|v| (parent.clone(), generics.clone(), v.clone()))
                    } else {
                        None
                    }
                });

                if let Some((parent, generics, variant)) = found {
                    if variant.fields.len() == args.len() {
                        let mut replacements = HashMap::new();
                        let mut mapped = vec![];
                        for p in &generics.params {
                            let meta = self.fresh_meta();
                            if let Some(bound) = &p.bound {
                                self.require_trait(bound.clone(), meta.clone(), *span);
                            }
                            replacements.insert(p.name.clone(), meta.clone());
                            mapped.push(meta);
                        }
                        for (arg, field) in args.iter().zip(variant.fields.iter()) {
                            let field_ty = field.substitute(&replacements);
                            self.check_expr(arg, ctx, Some(&field_ty))?;
                        }
                        Ok(Ty::named(parent, mapped))
                    } else {
                        Err(TyError::ArityMismatch {
                            callee: name.clone(),
                            expected: variant.fields.len(),
                            found: args.len(),
                            span: *span,
                        })
                    }
                } else if self.program.decls.contains_key(name) {
                    Err(TyError::NotAConstructor {
                        name: name.clone(),
                        span: *span,
                    })
                } else {
                    Err(TyError::UnknownConstructor {
                        name: name.clone(),
                        span: *span,
                    })
                }

                // It maps the declaration’s type parameters to fresh inference variables, records any declared bound with
                // require_trait as your Var arm does, and builds the constructed type.

                // If the expected type has the same head, unify with it now, so that an argument such as an unannotated
                // lambda is checked against a known type.

                // Each argument is then checked against its field’s type with the map applied.
            }
            Expr::Match(e, arms, span) => {
                // Match checks the scrutinee with no expected type.

                let val = self.check_expr(e, ctx, None)?;

                // If the scrutinee diverges, call dead_after with the
                // scrutinee’s span and the span of the match.
                if self.is_diverging(e.span()) {
                    self.dead_after(e.span(), *span);
                }

                // The result type is the expected type if there is
                // one, or a fresh variable.

                let result = if let Some(expected_type) = expected {
                    expected_type.clone()
                } else {
                    self.fresh_meta()
                };

                // Each arm checks, on its own copy of the context,
                // its pattern, its guard against Bool,
                // and its body against the result type.

                for arm in arms {
                    let mut map = HashMap::new();
                    let arm_ctx = self.check_pattern(&arm.pat, &val, ctx, &mut map)?;
                    if let Some(guard) = &arm.guard {
                        self.check_expr(guard, &arm_ctx, Some(&Ty::bool()))?;
                    }
                    self.check_expr(&arm.body, &arm_ctx, Some(&result))?;
                }

                // Exhaustiveness comes after every arm, so a disagreeing arm is reported ahead of a gap:
                // when is_exhaustive is false, the result is NonExhaustiveMatch at the match.

                if self.is_exhaustive(arms, &val) {
                    // If there is at least one arm and every body diverges, call record_diverging on the match.
                    let mut all_diverge = false;
                    for arm in arms {
                        if self.is_diverging(arm.body.span()) {
                            all_diverge = true;
                        }
                    }
                    if !arms.is_empty() && all_diverge {
                        self.record_diverging(*span);
                    }
                    Ok(result)
                } else {
                    Err(TyError::NonExhaustiveMatch { span: *span })
                }
            }
            Expr::Try(e, span) => {
                // M7’s Try arm compared the operand’s error type with the function’s and reported Mismatch when they differed.

                // From M8, before it reports that, it calls find_from(&have, &want, span) with the operand’s error type and the function’s.

                // When that gives a from, pass it to record_conversion at the ?’s span and give the form the operand’s Ok type.

                // Before M8, find_from always gives None, so one arm is right at both milestones, and when the error types already
                // agree nothing is recorded, so a program from M7 checks and runs as it did.

                // ? checks its operand with no expected type.

                let val = self.check_expr(e, ctx, None)?;

                // An operand that diverges calls dead_after and the form takes a fresh variable.

                if self.is_diverging(e.span()) {
                    let meta = self.fresh_meta();
                    self.record(*span, meta.clone());
                    Ok(meta)
                } else {
                    let val = self.resolve(&val); // the skeleton says "after resolving"
                    if let Some(ret) = ctx.ret() {
                        match val.kind {
                            TyKind::Named(name, args) if name == "Result" && args.len() == 2 => {
                                // build the two-fresh carrier, unify ret, then E with e2
                                let t = self.fresh_meta();
                                let e2 = self.fresh_meta(); // this is E'
                                let carrier = Ty::named("Result".to_string(), vec![t, e2.clone()]);
                                match self.unify(&ret, &carrier, *span) {
                                    Ok(()) => {
                                        let e = &args[1];
                                        // Then E must unify with E', and if it does not, the result is
                                        // Mismatch { expected: E', found: E, span }.
                                        if let Some(from) = self.find_from(e, &e2, *span) {
                                            self.record_conversion(*span, from);
                                        } else {
                                            self.unify(&e2, e, *span)?;
                                            if let TyKind::Meta(id) = ret.kind {
                                                self.note_try_pinned(id);
                                            }
                                        }
                                        // The form’s type is T.
                                        self.record(*span, args[0].clone());
                                        Ok(args[0].clone())
                                    }
                                    Err(_) => {
                                        if ctx.in_lambda() {
                                            Err(TyError::TryInLambda {
                                                found: ret,
                                                span: *span,
                                            })
                                        } else {
                                            Err(TyError::TryInNonCarrierFunction {
                                                ret,
                                                span: *span,
                                            })
                                        }
                                    }
                                }
                            }
                            TyKind::Named(name, args) if name == "Option" && args.len() == 1 => {
                                // build the one-fresh carrier, unify ret, no error comparison
                                let t = self.fresh_meta();
                                let carrier = Ty::named("Option".to_string(), vec![t]);
                                match self.unify(&ret, &carrier, *span) {
                                    Ok(()) => {
                                        if let TyKind::Meta(id) = ret.kind {
                                            self.note_try_pinned(id);
                                        }
                                        self.record(*span, args[0].clone());
                                        Ok(args[0].clone())
                                    }
                                    Err(_) => {
                                        if ctx.in_lambda() {
                                            Err(TyError::TryInLambda {
                                                found: ret,
                                                span: *span,
                                            })
                                        } else {
                                            Err(TyError::TryInNonCarrierFunction {
                                                ret,
                                                span: *span,
                                            })
                                        }
                                    }
                                }
                            }
                            TyKind::Meta(_) => {
                                if self.in_dead_code(*span) {
                                    let meta = self.fresh_meta();
                                    self.record(*span, meta.clone());
                                    Ok(meta)
                                } else {
                                    Err(TyError::Ambiguous { span: *span })
                                }
                            }
                            _ => Err(TyError::TryOnNonCarrier {
                                found: val,
                                span: *span,
                            }),
                        }
                    } else {
                        Err(TyError::ReturnOutsideFunction { span: *span })
                    }
                    // After resolving the operand’s type:

                    // A Result<T, E> requires the context’s return type, ctx.ret(),
                    // to unify with a Result of some fresh T' and E'.

                    // No return type at all is ReturnOutsideFunction, and a return
                    // type that will not unify is
                    // TryInNonCarrierFunction { ret, span }, or TryInLambda { found:
                    // ret, span } when ctx.in_lambda() holds.
                }
            }

            // ---- M8: objects ----
            Expr::Struct(name, fields, span) => {
                // Struct looks the name up with struct_decl, which gives the declaration’s generics and fields.

                // A name it does not find is NotAStruct when some other declaration has it and UnknownType when none does.

                // The arm then rejects a repeated field with DuplicateField, at that field’s value, and a missing one with MissingField,
                // at the literal.

                // instantiate_struct gives the literal’s type, with fresh inference variables for the struct’s parameters,
                // together with the instantiation that maps each parameter to its variable.

                // Check each field’s value against its declared type with that instantiation applied by Ty::substitute.

                // A field the declaration lacks is NoSuchField, at its value.

                if let Some(found_struct) = self.struct_decl(name) {
                    let mut names = vec![];
                    for field in fields {
                        if names.contains(&field.0) {
                            return Err(TyError::DuplicateField {
                                field: field.0.clone(),
                                span: field.1.span(),
                            });
                        }
                        names.push(field.0.clone())
                    }
                    let mut required_names = vec![];
                    for required_field in found_struct.clone().1 {
                        required_names.push(required_field.name.clone());
                        if !names.contains(&required_field.name) {
                            return Err(TyError::MissingField {
                                field: required_field.name,
                                span: *span,
                            });
                        }
                    }
                    let (lit_type, map) =
                        self.instantiate_struct(name, &found_struct.0, expected, *span)?;
                    let mut vals = vec![];
                    for field in fields {
                        let mut decl_ty = None;
                        for struct_field in found_struct.clone().1 {
                            if struct_field.name == *field.0 {
                                decl_ty = Some(struct_field.ty)
                            }
                        }
                        let field_ty = decl_ty.unwrap().substitute(&map);
                        let val = self.check_expr(&field.1, ctx, Some(&field_ty))?;
                        vals.push(val);
                    }
                    for field in fields {
                        if !required_names.contains(&field.0) {
                            return Err(TyError::NoSuchField {
                                field: field.0.clone(),
                                span: field.1.span(),
                            });
                        }
                    }
                    Ok(lit_type)
                } else if self.decl(name).is_some() {
                    Err(TyError::NotAStruct {
                        name: (*name).clone(),
                        span: *span,
                    })
                } else {
                    Err(TyError::UnknownType {
                        name: (*name).clone(),
                        span: *span,
                    })
                }
            }
            Expr::Field(stct, name, span) => {
                // Field infers the receiver’s type and resolves it.

                // For a struct type, the field’s type is its declared type with the struct’s parameters replaced by the type’s arguments,
                // and a missing field is NoSuchField.

                // An unsolved inference variable goes to M5’s undetermined, and any other type is FieldOfNonStruct { field, found, span }.

                let reciever = self.check_expr(stct, ctx, None)?;
                let reciever = self.resolve(&reciever);
                let kind = reciever.kind.clone();
                match kind {
                    TyKind::Named(struct_name, type_fields) => {
                        if let Some((gens, fields)) = self.struct_decl(&struct_name) {
                            let map = gens
                                .params
                                .iter()
                                .zip(type_fields.iter())
                                .map(|(p, a)| (p.name.clone(), a.clone()))
                                .collect();
                            for field in fields {
                                if field.name == *name {
                                    return Ok(field.ty.substitute(&map));
                                }
                            }
                            Err(TyError::NoSuchField {
                                field: (*name).clone(),
                                span: *span,
                            })
                        } else {
                            Err(TyError::FieldOfNonStruct {
                                field: (*name).clone(),
                                found: reciever.clone(),
                                span: *span,
                            })
                        }
                    }
                    TyKind::Meta(_) => Ok(self.undetermined(*span)?),
                    _ => Err(TyError::FieldOfNonStruct {
                        field: (*name).clone(),
                        found: reciever.clone(),
                        span: *span,
                    }),
                }
            }
            Expr::Method(stct, name, args, span) => {
                // Method first decides what the receiver is.
                // A receiver that is a bare name with no arguments and is in type_params is TypeParamCall,
                // since a type parameter has no head at run time. For any other bare name, type_receiver gives
                // the type an associated call is made on, with fresh variables for its parameters, or None when the
                // name is not a struct, a type, Int, Bool, or String. A type from type_receiver makes the call an
                // associated call. Any other receiver is inferred and resolved, and an unsolved variable makes the
                // call’s type undetermined.

                // find_method(&recv_ty, m, args, ctx, span) finds what the call can run: an impl’s method for the receiver’s
                // head, a built-in conformance’s, or the method a bounded type parameter’s trait declares. Where several
                // instances of a generic trait provide m, it chooses by the arguments and records the choice for the evaluator.
                // With nothing found, a receiver that is not a type name and is a struct with a field m is FieldNotMethod,
                // and anything else is NoSuchMethod.

                // A found method’s has_self gives the pairings: a method with self on a type name is NoReceiver, and
                // one without self on a value is NotAMethod, whose ty and is_param are the found method’s fields of those names.

                // method_sig(&found, &recv_ty, m, span) gives the method’s parameter types and result type with Self read as
                // the receiver’s type and an impl’s parameters solved from it. It reports NoSuchMethod for an impl at another
                // instance than the receiver’s and registers the impl’s own bounds. Then check the count (ArityMismatch) and
                // each argument against its parameter type. The call’s type is the result type.

                let bare = match stct.as_ref() {
                    Expr::Var(n, _) => Some(n),
                    Expr::Ctor(n, a, _) if a.is_empty() => Some(n),
                    _ => None,
                };

                if let Some(name) = bare {
                    if self.type_params.contains(name) {
                        return Err(TyError::TypeParamCall {
                            name: name.clone(),
                            span: *span,
                        });
                    }
                }

                let reciever = self.check_expr(stct, ctx, None)?;
                let bare_name = match stct.as_ref() {
                    Expr::Var(n, _) => Some(n),
                    Expr::Ctor(n, args, _) if args.is_empty() => Some(n),
                    _ => None,
                };
                let (resolved, is_associated) = if let Some(struct_name) = bare_name {
                    if let Some(ty) = self.type_receiver(struct_name) {
                        (ty, true)
                    } else {
                        (self.resolve(&reciever), false)
                    }
                } else {
                    (self.resolve(&reciever), false)
                };
                if let TyKind::Meta(_) = resolved.kind {
                    return self.undetermined(*span);
                }
                if let Some(found) = self.find_method(&resolved, name, args, ctx, *span)? {
                    if found.has_self {
                        if is_associated {
                            return Err(TyError::NoReceiver {
                                method: (*name).clone(),
                                span: *span,
                            });
                        }
                    } else {
                        if !is_associated {
                            return Err(TyError::NotAMethod {
                                method: (*name).clone(),
                                ty: found.ty,
                                is_param: found.is_param,
                                span: *span,
                            });
                        }
                    }
                    let (param_tys, result_ty) = self.method_sig(&found, &resolved, name, *span)?;
                    if args.len() != param_tys.len() {
                        return Err(TyError::ArityMismatch {
                            callee: (*name).clone(),
                            expected: param_tys.len(),
                            found: args.len(),
                            span: *span,
                        });
                    }
                    for (arg, param) in args.iter().zip(param_tys) {
                        self.check_expr(arg, ctx, Some(&param))?;
                    }
                    Ok(result_ty)
                } else {
                    let mut struct_name_found = None;
                    let field_not_method = match resolved.kind {
                        TyKind::Named(s, _) => {
                            struct_name_found = Some(s.clone());
                            self.struct_decl(&s)
                                .map(|(_, f)| f.iter().any(|fd| fd.name == *name))
                                .unwrap_or(false)
                        }
                        _ => false,
                    };
                    if field_not_method {
                        Err(TyError::FieldNotMethod {
                            field: (*name).clone(),
                            ty: struct_name_found.unwrap(),
                            span: *span,
                        })
                    } else {
                        Err(TyError::NoSuchMethod {
                            method: (*name).clone(),
                            span: *span,
                        })
                    }
                }
            }
        })();
        let result = result.and_then(|ty| {
            if let Some(expected) = expected {
                self.unify(expected, &ty, e.span())?;
            }
            Ok(ty)
        });
        self.depth -= 1;
        result
    }

    fn check_pattern(
        &mut self,
        p: &Pattern,
        scrut_ty: &Ty, // the scrutinee's type
        ctx: &Ctx,     // the context to extend
        bound: &mut HashMap<Name, Ty>,
    ) -> Result<Ctx, TyError> {
        // names bound so far (for | and non-linearity)) {

        match p {
            Pattern::Wild(_span) => Ok(ctx.clone()),
            Pattern::Lit(lit, span) => {
                let forced = match lit {
                    Lit::Int(_) => Ty::int(),
                    Lit::Bool(_) => Ty::bool(),
                    Lit::Str(_) => Ty::str(),
                    Lit::Unit => Ty::unit(),
                };
                self.unify(scrut_ty, &forced, *span)?;
                Ok(ctx.clone())
            }
            Pattern::Var(name, span) => {
                if bound.contains_key(name) {
                    return Err(TyError::NonLinearPattern {
                        name: name.clone(),
                        span: *span,
                    });
                }
                let m = self.fresh_meta();
                self.unify(scrut_ty, &m, *span)?;
                bound.insert(name.clone(), m.clone());
                Ok(ctx.extend(name.clone(), m))
            }
            Pattern::Ctor(name, patterns, span) => {
                let found = self.program.decls.iter().find_map(|(parent, decl)| {
                    if let Decl::Type(generics, variants) = decl {
                        variants
                            .iter()
                            .find(|v| &v.name == name)
                            .map(|v| (parent.clone(), generics.clone(), v.clone()))
                    } else {
                        None
                    }
                });
                match found {
                    Some((parent, generics, variant)) => {
                        if variant.fields.len() != patterns.len() {
                            return Err(TyError::ArityMismatch {
                                callee: name.clone(),
                                expected: variant.fields.len(),
                                found: patterns.len(),
                                span: *span,
                            });
                        }
                        let mut replacements = HashMap::new();
                        let mut mapped = vec![];
                        for p in &generics.params {
                            let meta = self.fresh_meta();
                            if let Some(trait_bound) = &p.bound {
                                self.require_trait(trait_bound.clone(), meta.clone(), *span);
                            }
                            replacements.insert(p.name.clone(), meta.clone());
                            mapped.push(meta);
                        }
                        let constructed = Ty::named(parent, mapped);
                        self.unify(scrut_ty, &constructed, *span)?;
                        let mut ctx_cur = ctx.clone();
                        for (pat, field) in patterns.iter().zip(variant.fields.iter()) {
                            let field_ty = field.substitute(&replacements);
                            ctx_cur = self.check_pattern(pat, &field_ty, &ctx_cur, bound)?;
                        }
                        Ok(ctx_cur)
                    }
                    None => {
                        if self.program.decls.contains_key(name) {
                            Err(TyError::NotAConstructor {
                                name: name.clone(),
                                span: *span,
                            })
                        } else {
                            Err(TyError::UnknownConstructor {
                                name: name.clone(),
                                span: *span,
                            })
                        }
                    }
                }
            }
            Pattern::Tuple(patterns, span) => {
                let mut metas = vec![];
                for _ in patterns {
                    metas.push(self.fresh_meta());
                }
                let tuple = Ty::tuple(metas.clone());
                self.unify(scrut_ty, &tuple, *span)?;
                let mut ctx_cur = ctx.clone();
                for (pat, meta) in patterns.iter().zip(metas) {
                    ctx_cur = self.check_pattern(pat, &meta, &ctx_cur, bound)?;
                }
                Ok(ctx_cur)
            }
            Pattern::List(patterns, optional_rest, span) => {
                let elem = self.fresh_meta();
                self.unify(scrut_ty, &Ty::list(elem.clone()), *span)?;
                let mut ctx_cur = ctx.clone();
                for pat in patterns {
                    ctx_cur = self.check_pattern(pat, &elem, &ctx_cur, bound)?;
                }
                if let Some(rest) = optional_rest {
                    ctx_cur = self.check_pattern(
                        &Pattern::Var(rest.clone(), *span),
                        &Ty::list(elem.clone()),
                        &ctx_cur,
                        bound,
                    )?;
                }
                Ok(ctx_cur)
            }
            Pattern::Cons(pattern, pattern1, span) => {
                let elem = self.fresh_meta();
                self.unify(scrut_ty, &Ty::list(elem.clone()), *span)?;
                let mut ctx_cur = ctx.clone();
                ctx_cur = self.check_pattern(pattern, &elem, &ctx_cur, bound)?;
                ctx_cur = self.check_pattern(pattern1, &Ty::list(elem.clone()), &ctx_cur, bound)?;
                Ok(ctx_cur)
            }
            Pattern::Struct(name, pattern_fields, span) => {
                let mut names = vec![];
                for (name, _) in pattern_fields {
                    if names.contains(name) {
                        return Err(TyError::DuplicateField {
                            field: name.clone(),
                            span: *span,
                        });
                    }
                    names.push(name.clone());
                }
                let fields = self.struct_decl(name).map(|(_, f)| f);
                match fields {
                    Some(fields) => {
                        self.unify(scrut_ty, &Ty::named(name.clone(), vec![]), *span)?;
                        let mut ctx_cur = ctx.clone();
                        for pattern_field in pattern_fields {
                            for field in &fields {
                                if pattern_field.0 == field.name {
                                    ctx_cur = self.check_pattern(
                                        &pattern_field.1,
                                        &field.ty,
                                        &ctx_cur,
                                        bound,
                                    )?;
                                }
                            }
                        }
                        Ok(ctx_cur)
                    }
                    None => Err(TyError::NotAStruct {
                        name: name.clone(),
                        span: *span,
                    }),
                }
            }
            Pattern::Or(pattern, pattern1, span) => {
                let mut bound1 = bound.clone();
                let left = self.check_pattern(pattern, scrut_ty, ctx, &mut bound1)?;
                let mut bound2 = bound.clone();
                let _right = self.check_pattern(pattern1, scrut_ty, ctx, &mut bound2)?;

                for key in bound1.keys() {
                    if !bound2.contains_key(key) {
                        return Err(TyError::OrPatternBindings {
                            name: key.clone(),
                            span: *span,
                        });
                    }
                }

                for key in bound2.keys() {
                    if !bound1.contains_key(key) {
                        return Err(TyError::OrPatternBindings {
                            name: key.clone(),
                            span: *span,
                        });
                    }
                }

                for key in bound1.keys() {
                    match self.unify(bound1.get(key).unwrap(), bound2.get(key).unwrap(), *span) {
                        Ok(_) => (),
                        Err(_) => {
                            return Err(TyError::OrPatternBindings {
                                name: key.clone(),
                                span: *span,
                            })
                        }
                    }
                }

                // The alternatives both bind the same names alike, so the whole
                // `|` binds them too: hand them back to the enclosing pattern.
                *bound = bound1.clone();
                Ok(left)
            }
        }

        // check_pattern takes a pattern, the scrutinee’s type, and a context to extend.

        // It also needs to know which variables this pattern has bound so far, to raise NonLinearPattern at the second
        // occurrence and to compare the sides of an |.

        // A ...rest binder goes through the same path as a variable, at the type of the list.

        // An | checks each side on its own context.

        // Both must bind the same names, and their types must unify, or the result is OrPatternBindings at the whole pattern.

        // A struct pattern looks its name up first.

        // It then rejects a repeated field, and instantiates the declaration’s type parameters as a constructor pattern
        // does before unifying with the scrutinee’s type.

        // Each named field’s pattern is checked against that field’s type with the map applied,
        // and an undeclared field is NoSuchField at the field’s pattern.

        // Every mismatch is reported at the pattern’s own span.

        // In a Mismatch, the scrutinee’s type is expected and the pattern’s is found.
    }

    /// Make `a` and `b` the same type, or fail with a `Mismatch` at `span`.
    /// While every type is known this is a structural comparison; once
    /// inference variables exist it also *solves* them (`Checker::solve`),
    /// with an occurs check so no type contains itself.
    pub fn unify(&mut self, a: &Ty, b: &Ty, span: Span) -> Result<(), TyError> {
        let a = self.resolve(a);
        let b = self.resolve(b);

        match (a.clone().kind, b.clone().kind) {
            (TyKind::Meta(id1), TyKind::Meta(id2)) => {
                if id1 != id2 {
                    self.solve(id1, b.clone());
                }
                Ok(())
            }
            (TyKind::Meta(id), _) => {
                if self.meta_in_meta(id, &b.clone()) {
                    return Err(TyError::InfiniteType { span });
                }
                self.solve(id, b.clone());
                Ok(())
            }
            (_, TyKind::Meta(id)) => {
                if self.meta_in_meta(id, &a.clone()) {
                    return Err(TyError::InfiniteType { span });
                }
                self.solve(id, a.clone());
                Ok(())
            }
            (TyKind::List(l1), TyKind::List(l2)) => self.unify(l1.as_ref(), l2.as_ref(), span),
            (TyKind::Tuple(l1), TyKind::Tuple(l2)) => {
                if l1.len() == l2.len() {
                    for (ty_l1, ty_l2) in l1.iter().zip(l2.iter()) {
                        self.unify(ty_l1, ty_l2, span)?;
                    }
                    Ok(())
                } else {
                    Err(TyError::Mismatch {
                        expected: a,
                        found: b,
                        span,
                    })
                }
            }
            (TyKind::Ref(left), TyKind::Ref(right)) => self.unify(&left, &right, span),
            (TyKind::Fn(params1, ret1), TyKind::Fn(params2, ret2)) => {
                self.unify(&ret1, &ret2, span)?;
                if params1.len() == params2.len() {
                    for (param1, param2) in params1.iter().zip(params2.iter()) {
                        self.unify(param1, param2, span)?;
                    }
                    Ok(())
                } else {
                    Err(TyError::Mismatch {
                        expected: a,
                        found: b,
                        span,
                    })
                }
            }
            (TyKind::Named(name1, args1), TyKind::Named(name2, args2)) => {
                if args1.len() == args2.len() && name1 == name2 {
                    for (arg1, arg2) in args1.iter().zip(args2.iter()) {
                        self.unify(arg1, arg2, span)?;
                    }
                    Ok(())
                } else {
                    Err(TyError::Mismatch {
                        expected: a,
                        found: b,
                        span,
                    })
                }
            }
            _ => {
                if a != b {
                    Err(TyError::Mismatch {
                        expected: a.clone(),
                        found: b.clone(),
                        span,
                    })
                } else {
                    Ok(())
                }
            }
        }
    }

    /// Type-check one rule (Appendix D, "Relations"): bind each generator's
    /// logic variables at their relation's column types, check the head's
    /// terms against the head relation's columns, and check every filter
    /// against `Bool`. A distinct judgment from `check_expr`, which it calls
    /// for the filters; the driver runs it over each rule once relations
    /// arrive.
    pub fn check_rule(&mut self, rule: &Rule) -> Result<(), TyError> {
        let mut new_ctx = Ctx::new(None, None);
        match self.decl(rule.head.name.as_str()).cloned() {
            Some(Decl::Relation(rel)) => {
                // Bind each generator's logic variables at their relation's
                // column types; a head term is then checked against the head
                // relation's columns, where a variable meets the column it is
                // bound to if the generator is ill-typed.
                let generator_flags = check_generators(&self.program, rule).unwrap_or_default();
                for (expr, is_generator) in rule.body.iter().zip(&generator_flags) {
                    if !*is_generator {
                        continue;
                    }
                    if let Expr::Call(callee, args, span) = expr {
                        if let Expr::Var(name, _) = callee.as_ref() {
                            if let Some(Decl::Relation(cols)) = self.decl(name) {
                                let cols = cols.clone();
                                for (arg, col) in args.iter().zip(cols.iter()) {
                                    if let Expr::Var(vname, vspan) = arg {
                                        let existing = new_ctx.lookup(vname);
                                        let col_ty = col.clone();
                                        match existing {
                                            Some(t) => self.unify(&t, &col_ty, *vspan)?,
                                            None => {
                                                new_ctx = new_ctx.extend(vname.clone(), col_ty);
                                            }
                                        }
                                        let _ = (*span, *vspan);
                                    }
                                    if let Expr::Lit(l, span) = arg {
                                        let val = match *l {
                                            Lit::Int(_) => Ty::int(),
                                            Lit::Bool(_) => Ty::bool(),
                                            Lit::Str(_) => Ty::str(),
                                            Lit::Unit => Ty::unit(),
                                        };
                                        self.unify(&val, col, *span)?
                                    }
                                }
                            }
                        }
                    }
                }
                // The head's terms: a variable is checked against its column
                // (blamed at the head atom), a literal must meet its column.
                for (term, rel_spot) in rule.head.terms.iter().zip(&rel) {
                    match term {
                        Term::Var(name) => {
                            if let Some(t) = new_ctx.lookup(name) {
                                self.unify(&t, rel_spot, rule.head.span)?;
                            }
                        }
                        Term::Lit(lit) => {
                            self.unify(
                                &match *lit {
                                    Lit::Int(_) => Ty::int(),
                                    Lit::Bool(_) => Ty::bool(),
                                    Lit::Str(_) => Ty::str(),
                                    Lit::Unit => Ty::unit(),
                                },
                                rel_spot,
                                rule.head.span,
                            )?;
                        }
                    }
                }

                for (expr, is_generator) in rule.body.iter().zip(&generator_flags) {
                    if !*is_generator {
                        self.check_expr(expr, &new_ctx, Some(&Ty::bool()))?;
                    }
                }
                Ok(())
            }
            _ => Err(TyError::UndeclaredRelation {
                name: rule.head.name.clone(),
                span: rule.head.span,
            }),
        }
    }

    /// Exhaustiveness (T-Match's last premise): whether the unguarded arms
    /// cover every value of `scrut_ty`. A guarded arm contributes no row,
    /// since its guard may fail. Builds one `Pat` per unguarded arm with
    /// `normalize` and asks `exhaustive::covers`, passing `signature`.
    fn is_exhaustive(&self, arms: &[Arm], scrut_ty: &Ty) -> bool {
        let mut unguarded_arms = vec![];
        for arm in arms {
            if arm.guard.is_none() {
                unguarded_arms.push(arm)
            }
        }
        let mut normalized_arms = vec![];
        for arm in unguarded_arms {
            normalized_arms.push(self.normalize(&arm.pat));
        }
        covers(&normalized_arms, scrut_ty, &|ty: &Ty| self.signature(ty))
    }

    /// A pattern as the usefulness test sees it. A variable is `Pat::Wild`.
    /// A literal is a constructor with no arguments. A tuple pattern is
    /// `Con::Tuple(width)` over its parts. A list is built from `Con::Nil`
    /// and `Con::Cons(head, tail)`: `[p, q]` is `Cons(p, Cons(q, Nil))`, and
    /// `[p, ...rest]` is `Cons(p, Wild)`. A struct pattern is
    /// `Con::Struct(name)` over every declared field in declaration order,
    /// an unmentioned field as `Pat::Wild`.
    #[allow(clippy::only_used_in_recursion)]
    fn normalize(&self, p: &Pattern) -> Pat {
        match p {
            Pattern::Wild(_) | Pattern::Var(_, _) => Pat::Wild,
            Pattern::Lit(lit, _) => Pat::Con(
                match lit {
                    Lit::Int(n) => Con::Int(*n),
                    Lit::Bool(b) => Con::Bool(*b),
                    Lit::Str(s) => Con::Str(s.clone()),
                    Lit::Unit => Con::Unit,
                },
                vec![],
            ),
            Pattern::Ctor(name, patterns, _span) => {
                let mut subs = vec![];
                for pat in patterns {
                    subs.push(self.normalize(pat))
                }
                Pat::Con(Con::Ctor(name.clone()), subs)
            }
            Pattern::Tuple(patterns, _span) => {
                let mut subs = vec![];
                for pat in patterns {
                    subs.push(self.normalize(pat))
                }
                Pat::Con(Con::Tuple(patterns.len()), subs)
            }
            Pattern::List(patterns, optional_tail, _span) => {
                let mut subs = vec![];
                for pat in patterns {
                    subs.push(self.normalize(pat))
                }
                let mut chain = if optional_tail.is_some() {
                    Pat::Wild
                } else {
                    Pat::Con(Con::Nil, vec![])
                };
                for sub in subs.iter().rev() {
                    chain = Pat::Con(Con::Cons, vec![sub.clone(), chain])
                }
                chain
            }
            Pattern::Cons(pattern, pattern1, _span) => Pat::Con(
                Con::Cons,
                vec![self.normalize(pattern), self.normalize(pattern1)],
            ),
            Pattern::Struct(name, fields, _span) => {
                let mut pats = vec![];
                if let Some(decl_fields) = self.struct_decl(name).map(|(_, f)| f) {
                    for df in &decl_fields {
                        let pat = fields
                            .iter()
                            .find(|f| f.0 == df.name)
                            .map(|f| self.normalize(&f.1))
                            .unwrap_or(Pat::Wild);
                        pats.push(pat);
                    }
                } else {
                    for field in fields {
                        pats.push(self.normalize(&field.1));
                    }
                }
                Pat::Con(Con::Struct(name.clone()), pats)
            }
            Pattern::Or(pattern, pattern1, _span) => Pat::Or(
                Box::new(self.normalize(pattern)),
                Box::new(self.normalize(pattern1)),
            ),
        }
    }

    /// The constructors of `ty`, each with its argument types, or `None`
    /// for a type only a wildcard covers: `Int`, `String`, a function, a
    /// reference, a type parameter, an unsolved variable. Resolve `ty`
    /// first. A generic type's constructors take its type arguments: the
    /// signature of `Option<Bool>` is `Some` with `[Bool]`, then `None`.
    fn signature(&self, ty: &Ty) -> Option<Signature> {
        let resolved_ty = self.resolve(ty);
        match resolved_ty.kind {
            TyKind::Unit => Some(vec![(Con::Unit, vec![])]),
            TyKind::Bool => Some(vec![(Con::Bool(true), vec![]), (Con::Bool(false), vec![])]),
            TyKind::Tuple(ts) => Some(vec![(Con::Tuple(ts.len()), ts.to_vec())]),
            TyKind::List(elem) => Some(vec![
                (Con::Nil, vec![]),
                (
                    Con::Cons,
                    vec![elem.as_ref().clone(), Ty::list(elem.as_ref().clone())],
                ),
            ]),
            TyKind::Named(name, elements) => {
                if let Some(decl) = self.program.decls.get(&name) {
                    match decl {
                        Decl::Type(gens, variants) => {
                            // type param name -> the concrete type that filled it
                            let map: HashMap<Name, Ty> = gens
                                .params
                                .iter()
                                .zip(elements.iter())
                                .map(|(p, a)| (p.name.clone(), a.clone()))
                                .collect();
                            Some(
                                variants
                                    .iter()
                                    .map(|v| {
                                        let field_tys =
                                            v.fields.iter().map(|f| f.substitute(&map)).collect();
                                        (Con::Ctor(v.name.clone()), field_tys)
                                    })
                                    .collect(),
                            )
                        }
                        Decl::Struct(gens, fields) => {
                            let map: HashMap<Name, Ty> = gens
                                .params
                                .iter()
                                .zip(elements.iter())
                                .map(|(p, a)| (p.name.clone(), a.clone()))
                                .collect();
                            let mut types = vec![];
                            for field in fields {
                                types.push(field.ty.substitute(&map))
                            }
                            Some(vec![(Con::Struct(name), types)])
                        }
                        _ => None,
                    }
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

/// Provided helpers (Milestone M5): plumbing that no typing rule describes.
/// Paste this module at the end of the file, unchanged.
mod helpers {
    use crate::ast::{Decl, Expr, Name, Span, Ty, TyKind};
    use crate::types::{Checker, Ctx, TyError};
    use std::ops::Range;

    type Res<T> = Result<T, TyError>;
    type Bounds = Range<usize>;

    impl Checker {
        /// A type annotation written inside a body (`let x: T`, `|x: T|`): `Self`
        /// resolved to the enclosing `impl`'s type, and every name it uses checked
        /// to be a declared type or a type parameter in scope (`Self` outside an
        /// `impl` names no type).
        /// The relation's column types for a query form: a local of the name is
        /// in the way (`NotARelation`), a declared non-relation is
        /// `NotARelation`, and a name nothing declares is `UndeclaredRelation`
        /// (a native included, which a query cannot name).
        pub fn relation_cols(&mut self, ctx: &Ctx, name: &Name, span: Span) -> Res<Vec<Ty>> {
            if ctx.lookup(name).is_some() {
                return Err(TyError::NotARelation {
                    name: name.clone(),
                    span,
                });
            }
            match self.decl(name) {
                Some(Decl::Relation(cols)) => Ok(cols.clone()),
                Some(_) => Err(TyError::NotARelation {
                    name: name.clone(),
                    span,
                }),
                None => {
                    if self.native_fn_type(name, span).is_some() {
                        Err(TyError::NotARelation {
                            name: name.clone(),
                            span,
                        })
                    } else {
                        Err(TyError::UndeclaredRelation {
                            name: name.clone(),
                            span,
                        })
                    }
                }
            }
        }

        pub fn annotation(&self, ty: &Ty, ctx: &Ctx, span: Span) -> Res<Ty> {
            let ty = match ctx.self_ty() {
                Some(self_ty) => ty.with_self(&self_ty),
                None => ty.clone(),
            };
            self.validate_type(&ty, span)?;
            Ok(ty)
        }

        /// The type of a native prelude function (Appendix C, "Functions").
        /// `print` / `println` / `to_string` carry a `Print` bound and `contains`
        /// an `Eq` bound; until M8 `len` carries `Len` and `min` / `max` /
        /// `minimum` / `maximum` carry `Ord`, which the built-in types satisfy.
        /// `None` for a name that is not a native primitive.
        pub fn native_fn_type(&mut self, name: &str, span: Span) -> Option<Ty> {
            let opt = |t: Ty| Ty::named("Option".to_string(), vec![t]);
            let sig = match name {
                "print" | "println" => {
                    let t = self.fresh_meta();
                    self.require_bound("Print".to_string(), t.clone(), span);
                    Ty::func(vec![t], Ty::unit())
                }
                "to_string" => {
                    let t = self.fresh_meta();
                    self.require_bound("Print".to_string(), t.clone(), span);
                    Ty::func(vec![t], Ty::str())
                }
                "abs" => Ty::func(vec![Ty::int()], Ty::int()),
                "even" | "odd" => Ty::func(vec![Ty::int()], Ty::bool()),
                "range" => Ty::func(vec![Ty::int(), Ty::int()], Ty::list(Ty::int())),
                #[cfg(not(feature = "m8"))]
                "len" => {
                    let t = self.fresh_meta();
                    self.require_bound("Len".to_string(), t.clone(), span);
                    Ty::func(vec![t], Ty::int())
                }
                #[cfg(not(feature = "m8"))]
                "min" | "max" => {
                    let t = self.fresh_meta();
                    self.require_bound("Ord".to_string(), t.clone(), span);
                    Ty::func(vec![t.clone(), t.clone()], t)
                }
                #[cfg(not(feature = "m8"))]
                "minimum" | "maximum" => {
                    let t = self.fresh_meta();
                    self.require_bound("Ord".to_string(), t.clone(), span);
                    Ty::func(vec![Ty::list(t.clone())], opt(t))
                }
                "contains" => {
                    let t = self.fresh_meta();
                    self.require_bound("Eq".to_string(), t.clone(), span);
                    Ty::func(vec![Ty::list(t.clone()), t], Ty::bool())
                }
                "head" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![Ty::list(t.clone())], opt(t))
                }
                "tail" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![Ty::list(t.clone())], opt(Ty::list(t)))
                }
                "unwrap_or" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![opt(t.clone()), t.clone()], t)
                }
                "map" => {
                    let (a, b) = (self.fresh_meta(), self.fresh_meta());
                    Ty::func(
                        vec![Ty::list(a.clone()), Ty::func(vec![a], b.clone())],
                        Ty::list(b),
                    )
                }
                "filter" => {
                    let a = self.fresh_meta();
                    let keep = Ty::func(vec![a.clone()], Ty::bool());
                    Ty::func(vec![Ty::list(a.clone()), keep], Ty::list(a))
                }
                "fold" => {
                    let (a, b) = (self.fresh_meta(), self.fresh_meta());
                    Ty::func(
                        vec![
                            Ty::list(a.clone()),
                            b.clone(),
                            Ty::func(vec![b.clone(), a], b.clone()),
                        ],
                        b,
                    )
                }
                "is_some" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![opt(t)], Ty::bool())
                }
                "read_int" => Ty::func(vec![], Ty::int()),
                "read_bool" => Ty::func(vec![], Ty::bool()),
                "read_line" => Ty::func(vec![], Ty::str()),
                "read_int_opt" => Ty::func(vec![], opt(Ty::int())),
                "read_bool_opt" => Ty::func(vec![], opt(Ty::bool())),
                "read_line_opt" => Ty::func(vec![], opt(Ty::str())),
                _ => return None,
            };
            Some(sig)
        }

        /// The type of the top-level global `x`: its annotation, or the type
        /// the driver recorded for its initializer. `None` if `x` is not a
        /// global.
        pub fn global_type(&mut self, x: &Name) -> Option<Res<Ty>> {
            let (annot, init) = match self.decl(x) {
                Some(Decl::Global(annot, init)) => (annot.clone(), init.clone()),
                _ => return None,
            };
            Some(match (annot, self.global_types.get(x)) {
                (Some(ty), _) => Ok(ty),
                (None, Some(ty)) => Ok(ty.clone()),
                (None, None) => self.check_expr(&init, &Ctx::new(None, None), None),
            })
        }

        /// Synthesize the type of a call's callee, resolved, and note what the
        /// call's bookkeeping needs: a named callee is exempt from the
        /// determination rule, and the bounds the callee's type carries come
        /// back as a range to pass to `finish_call`.
        pub fn check_callee(&mut self, f: &Expr, ctx: &Ctx) -> Res<(Ty, Bounds)> {
            let start = self.obligations.len();
            let ty = self.check_expr(f, ctx, None)?;
            if matches!(f, Expr::Var(..)) {
                self.note_callee(f.span());
            }
            Ok((self.resolve(&ty), start..self.obligations.len()))
        }

        /// Call after checking a call's arguments against the parameter types
        /// `param_tys`: a bound the callee placed on a type parameter is
        /// reported at the argument whose parameter mentions it, or at the
        /// whole call if none does.
        pub fn finish_call(
            &mut self,
            bounds: Bounds,
            param_tys: &[Ty],
            args: &[Expr],
            call_span: Span,
        ) {
            for i in bounds {
                let want = &self.obligations[i].1;
                let blamed = param_tys.iter().position(|p| contains_ty(p, want));
                self.obligations[i].2 = match blamed {
                    Some(j) => args[j].span(),
                    None => call_span,
                };
            }
        }

        /// An operand whose type is still unknown where its rule needs it: in
        /// code that never runs nothing is required of it; elsewhere its type
        /// is undetermined.
        pub fn undetermined(&mut self, span: Span) -> Res<Ty> {
            if self.in_dead_code(span) {
                Ok(self.fresh_meta())
            } else {
                Err(TyError::Ambiguous { span })
            }
        }

        pub fn meta_in_meta(&mut self, id: u32, ty: &Ty) -> bool {
            contains_ty(ty, &Ty::meta(id))
        }
    }

    /// Whether `needle` occurs in `hay` (structurally, spans aside).
    fn contains_ty(hay: &Ty, needle: &Ty) -> bool {
        if hay == needle {
            return true;
        }
        let any = |ts: &[Ty]| ts.iter().any(|t| contains_ty(t, needle));
        match &hay.kind {
            TyKind::Tuple(ts) | TyKind::Named(_, ts) => any(ts),
            TyKind::List(t) | TyKind::Ref(t) => contains_ty(t, needle),
            TyKind::Fn(ps, r) => any(ps) || contains_ty(r, needle),
            _ => false,
        }
    }
}

/// Provided helpers (Milestone M7): the usefulness test behind
/// exhaustiveness checking. Paste this module at the end of the file,
/// unchanged. Until `is_exhaustive` calls `covers`, nothing reaches this
/// module, so `dead_code` is allowed here.
#[allow(dead_code)]
pub mod exhaustive {
    use crate::ast::{Name, Ty};
    use std::collections::HashSet;

    /// A pattern as the usefulness test sees it: a wildcard, a constructor
    /// applied to sub-patterns, or two alternatives. A variable is a
    /// wildcard here, since it matches anything.
    #[derive(Clone, Debug)]
    pub enum Pat {
        Wild,
        Con(Con, Vec<Pat>),
        Or(Box<Pat>, Box<Pat>),
    }

    /// The constructor at the head of a pattern. Literals are constructors
    /// with no arguments; a tuple of width n is one constructor of arity n;
    /// a list is `Nil` or `Cons(head, tail)`; a struct is one constructor
    /// whose arguments are its fields in declaration order.
    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub enum Con {
        Int(i64),
        Bool(bool),
        Str(String),
        Unit,
        Tuple(usize),
        Nil,
        Cons,
        Ctor(Name),
        Struct(Name),
    }

    /// A type's constructors, each with its argument types.
    pub type Signature = Vec<(Con, Vec<Ty>)>;

    /// The function `covers` asks for a type's signature: `None` for a type
    /// that only a wildcard covers (`Int`, `String`, a function, ...).
    pub type SignatureOf<'a> = dyn Fn(&Ty) -> Option<Signature> + 'a;

    /// One row of the pattern matrix: a pattern per column.
    type Row = Vec<Pat>;

    /// Whether the rows cover every value of `ty`: no value of that type
    /// escapes all of them.
    pub fn covers(rows: &[Pat], ty: &Ty, signature: &SignatureOf<'_>) -> bool {
        let matrix: Vec<Row> = rows.iter().map(|p| vec![p.clone()]).collect();
        !useful(&matrix, &[Pat::Wild], std::slice::from_ref(ty), signature)
    }

    /// Whether some value (of `tys`, one type per column) matches `q` and
    /// no row of `rows`.
    fn useful(rows: &[Row], q: &[Pat], tys: &[Ty], sig: &SignatureOf<'_>) -> bool {
        let Some((head, q_rest)) = q.split_first() else {
            return rows.is_empty();
        };
        let (ty, tys_rest) = (&tys[0], &tys[1..]);
        // Continue with `pats` in place of the first column.
        let go = |rows2: &[Row], pats: Vec<Pat>, arg_tys: Vec<Ty>| {
            let mut q2 = pats;
            q2.extend_from_slice(q_rest);
            let mut tys2 = arg_tys;
            tys2.extend_from_slice(tys_rest);
            useful(rows2, &q2, &tys2, sig)
        };
        match head {
            Pat::Or(a, b) => {
                go(rows, vec![(**a).clone()], vec![ty.clone()])
                    || go(rows, vec![(**b).clone()], vec![ty.clone()])
            }
            Pat::Con(c, args) => {
                let arg_tys = arg_types(sig(ty), c, args.len());
                go(&specialize(rows, c, args.len()), args.clone(), arg_tys)
            }
            Pat::Wild => {
                let heads = head_constructors(rows);
                let complete = sig(ty).filter(|cons| is_complete(cons, &heads));
                match complete {
                    Some(cons) => cons.into_iter().any(|(c, arg_tys)| {
                        let rows2 = specialize(rows, &c, arg_tys.len());
                        go(&rows2, vec![Pat::Wild; arg_tys.len()], arg_tys)
                    }),
                    None => useful(&default_rows(rows), q_rest, tys_rest, sig),
                }
            }
        }
    }

    /// Constructor `c`'s argument types, or `n` placeholders when the type
    /// has no signature (a literal of `Int` or `String`).
    fn arg_types(sig: Option<Signature>, c: &Con, n: usize) -> Vec<Ty> {
        let found = sig.and_then(|s| s.into_iter().find(|(k, _)| k == c));
        match found {
            Some((_, tys)) => tys,
            None => vec![Ty::meta(u32::MAX); n],
        }
    }

    /// Whether every constructor of a (non-empty) signature heads some row.
    fn is_complete(sig: &Signature, heads: &HashSet<Con>) -> bool {
        !sig.is_empty() && sig.iter().all(|(c, _)| heads.contains(c))
    }

    /// Every constructor at the head of some row, alternatives flattened.
    fn head_constructors(rows: &[Row]) -> HashSet<Con> {
        fn heads(p: &Pat, out: &mut HashSet<Con>) {
            match p {
                Pat::Wild => {}
                Pat::Con(c, _) => {
                    out.insert(c.clone());
                }
                Pat::Or(a, b) => {
                    heads(a, out);
                    heads(b, out);
                }
            }
        }
        let mut out = HashSet::new();
        for p in rows.iter().filter_map(|row| row.first()) {
            heads(p, &mut out);
        }
        out
    }

    /// The rows specialized to constructor `c` of arity `n`: a row headed
    /// by `c` gives its arguments then its other columns, a row headed by a
    /// wildcard gives `n` wildcards then its other columns, and a row headed
    /// by another constructor is dropped.
    fn specialize(rows: &[Row], c: &Con, n: usize) -> Vec<Row> {
        let mut out = Vec::new();
        for row in rows {
            let Some((head, rest)) = row.split_first() else {
                continue;
            };
            match head {
                Pat::Con(k, args) if k == c => {
                    out.push([args.as_slice(), rest].concat());
                }
                Pat::Con(..) => {}
                Pat::Wild => {
                    let wilds = vec![Pat::Wild; n];
                    out.push([wilds.as_slice(), rest].concat());
                }
                Pat::Or(a, b) => {
                    for alt in [a, b] {
                        let r = [std::slice::from_ref(&**alt), rest].concat();
                        out.extend(specialize(&[r], c, n));
                    }
                }
            }
        }
        out
    }

    /// The rows headed by a wildcard, without that column.
    fn default_rows(rows: &[Row]) -> Vec<Row> {
        let mut out = Vec::new();
        for row in rows {
            let Some((head, rest)) = row.split_first() else {
                continue;
            };
            match head {
                Pat::Wild => out.push(rest.to_vec()),
                Pat::Con(..) => {}
                Pat::Or(a, b) => {
                    for alt in [a, b] {
                        let r = [std::slice::from_ref(&**alt), rest].concat();
                        out.extend(default_rows(&[r]));
                    }
                }
            }
        }
        out
    }
}

/// Provided helpers (Milestone M8): finding the method a call names, and
/// the instantiation a struct literal needs. Paste this module at the end
/// of the file, unchanged.
mod objects {
    use crate::ast::{Decl, Expr, Field, Generics, Method, Name, Sig, Span};
    use crate::ast::{TraitRef, Ty, TyKind};
    use crate::types::{builtin_conforms, head_key, Checker, Ctx, TyError};
    use std::collections::HashMap;

    type Res<T> = Result<T, TyError>;
    type Subst = HashMap<Name, Ty>;
    /// The `from` a `?` converts through, if one applies.
    type Conversion = Option<Method>;

    /// A method a call can run, as [`Checker::find_method`] found it.
    pub struct Found {
        /// whether the method takes `self`
        pub has_self: bool,
        /// the receiver as a `NotAMethod` error names it
        pub ty: String,
        /// whether it was found through a type parameter's bound
        pub is_param: bool,
        how: How,
    }

    enum How {
        /// a method of an `impl`: its generics, the type it extends, and it
        Impl(Box<(Generics, Ty, Method)>),
        /// a trait's signature: a built-in conformance, or a bound
        Sig(Sig),
    }

    impl Checker {
        /// The generics and fields of the struct `name`, if it is one.
        pub fn struct_decl(&self, name: &str) -> Option<(Generics, Vec<Field>)> {
            match self.decl(name) {
                Some(Decl::Struct(g, fields)) => Some((g.clone(), fields.clone())),
                _ => None,
            }
        }

        /// The type a bare name stands for as the receiver of an associated
        /// call: a struct or `type` with fresh variables for its parameters,
        /// or `Int`, `Bool`, `String`. `None` for any other name.
        pub fn type_receiver(&mut self, name: &str) -> Option<Ty> {
            match name {
                "Int" => return Some(Ty::int()),
                "Bool" => return Some(Ty::bool()),
                "String" => return Some(Ty::str()),
                _ => {}
            }
            let generics = match self.decl(name) {
                Some(Decl::Struct(g, _)) | Some(Decl::Type(g, _)) => g.clone(),
                _ => return None,
            };
            let map = self.fresh_for(&generics);
            Some(Ty::named(name.to_string(), args_of(&generics, &map)))
        }

        /// A struct literal's type, with fresh variables for the struct's
        /// parameters, its declared bounds required, and an expected type of
        /// the same head unified in. Also returns the instantiation, to apply
        /// to each field's declared type with `Ty::substitute`.
        pub fn instantiate_struct(
            &mut self,
            name: &str,
            generics: &Generics,
            expected: Option<&Ty>,
            span: Span,
        ) -> Res<(Ty, Subst)> {
            let map = self.fresh_for(generics);
            self.require_bounds(generics, &map, span);
            let ty = Ty::named(name.to_string(), args_of(generics, &map));
            if let Some(want) = expected.map(|t| self.resolve(t)) {
                if same_head(&ty, &want) {
                    self.unify(&ty, &want, span)?;
                }
            }
            Ok((ty, map))
        }

        /// The method `m` that a call on a receiver of type `recv` can run:
        /// an `impl`'s method for the receiver's head, a built-in
        /// conformance's, or the trait method a bounded type parameter
        /// promises. Where several instances of a generic trait provide `m`,
        /// the arguments choose, and the choice is recorded for the
        /// evaluator. `None` when nothing provides `m`.
        pub fn find_method(
            &mut self,
            recv: &Ty,
            m: &str,
            args: &[Expr],
            ctx: &Ctx,
            span: Span,
        ) -> Res<Option<Found>> {
            let mut cands = self.impl_methods(recv, m);
            if cands.len() > 1 {
                cands = self.choose_instance(cands, recv, m, args, ctx, span)?;
            }
            if let Some((generics, impl_ty, method)) = cands.into_iter().next() {
                let ty = head_key(recv).unwrap_or_else(|| "T".to_string());
                return Ok(Some(Found {
                    has_self: method.has_self,
                    ty,
                    is_param: false,
                    how: How::Impl(Box::new((generics, impl_ty, method))),
                }));
            }
            if let Some(sig) = self.builtin_sig(recv, m) {
                return Ok(Some(self.found_sig(sig, recv)));
            }
            if let Some(sig) = self.bound_sig(recv, m) {
                return Ok(Some(self.found_sig(sig, recv)));
            }
            Ok(None)
        }

        /// The parameter types and the result type of a found method, with
        /// `Self` read as `recv` and an `impl`'s parameters solved from
        /// `recv`. An `impl` at another instance than `recv`'s is
        /// `NoSuchMethod`; an `impl`'s own bounds are required at the call.
        pub fn method_sig(
            &mut self,
            found: &Found,
            recv: &Ty,
            m: &str,
            span: Span,
        ) -> Res<(Vec<Ty>, Ty)> {
            let (map, params, ret): (Subst, Vec<Ty>, Ty) = match &found.how {
                How::Sig(sig) => {
                    let ps = sig.params.iter().map(|p| p.ty.clone()).collect();
                    (Subst::new(), ps, sig.ret.clone())
                }
                How::Impl(b) => {
                    let (generics, impl_ty, method) = &**b;
                    let map = self.fresh_for(generics);
                    let impl_ty = impl_ty.substitute(&map).with_self(recv);
                    let saved = self.metas.clone();
                    if self.unify(&impl_ty, recv, span).is_err() {
                        self.metas = saved;
                        return Err(TyError::NoSuchMethod {
                            method: m.to_string(),
                            span,
                        });
                    }
                    self.require_bounds(generics, &map, span);
                    let ps = method.params.iter().map(|p| p.ty.clone()).collect();
                    (map, ps, method.ret.clone())
                }
            };
            let inst = |t: &Ty| t.substitute(&map).with_self(recv);
            Ok((params.iter().map(inst).collect(), inst(&ret)))
        }

        /// The `from` of the `impl From<src> for tgt` that converts a `?`'s
        /// error type `src` into the function's `tgt`, with the impl's own
        /// bounds required. Always `None` before M8, where the two error
        /// types must agree.
        pub fn find_from(&mut self, src: &Ty, tgt: &Ty, span: Span) -> Conversion {
            if !cfg!(feature = "m8") {
                return None;
            }
            let impls = self.program().impls.clone();
            for imp in &impls {
                let Some(tr) = &imp.trait_ else { continue };
                if tr.name != "From" || tr.args.len() != 1 {
                    continue;
                }
                let saved = self.metas.clone();
                let map = self.fresh_for(&imp.generics);
                let covers = self.unify(&imp.ty.substitute(&map), tgt, span).is_ok()
                    && self.unify(&tr.args[0].substitute(&map), src, span).is_ok();
                if !covers {
                    self.metas = saved;
                    continue;
                }
                self.require_bounds(&imp.generics, &map, span);
                return imp.methods.iter().find(|m| m.name == "from").cloned();
            }
            None
        }

        /// Every `impl` method named `m` for the receiver's head.
        fn impl_methods(&self, recv: &Ty, m: &str) -> Vec<(Generics, Ty, Method)> {
            let Some(key) = head_key(recv) else {
                return Vec::new();
            };
            let mut out = Vec::new();
            for imp in &self.program().impls {
                if head_key(&imp.ty).as_deref() != Some(key.as_str()) {
                    continue;
                }
                if let Some(meth) = imp.methods.iter().find(|x| x.name == m) {
                    out.push((imp.generics.clone(), imp.ty.clone(), meth.clone()));
                }
            }
            out
        }

        /// Of several instances' methods, the one the arguments fit, recorded
        /// at the call; none fitting keeps the first, for its argument check
        /// to report. A lambda fits any function type of its arity.
        fn choose_instance(
            &mut self,
            candidates: Vec<(Generics, Ty, Method)>,
            recv: &Ty,
            m: &str,
            args: &[Expr],
            ctx: &Ctx,
            span: Span,
        ) -> Res<Vec<(Generics, Ty, Method)>> {
            let mut atys: Vec<Result<Ty, usize>> = Vec::with_capacity(args.len());
            for a in args {
                atys.push(match a {
                    Expr::Lambda(ps, _, _) => Err(ps.len()),
                    _ => Ok(self.check_expr(a, ctx, None)?),
                });
            }
            let mut fits = Vec::new();
            for c in &candidates {
                let saved = self.metas.clone();
                let ok = self.fits(c, recv, &atys, span);
                self.metas = saved;
                if ok {
                    fits.push(c.clone());
                }
            }
            match fits.len() {
                0 => Ok(candidates.into_iter().take(1).collect()),
                1 => {
                    self.record_conversion(span, fits[0].2.clone());
                    Ok(fits)
                }
                _ => Err(TyError::AmbiguousMethod {
                    method: m.to_string(),
                    span,
                }),
            }
        }

        /// Whether a candidate's signature fits the receiver and arguments.
        fn fits(
            &mut self,
            c: &(Generics, Ty, Method),
            recv: &Ty,
            atys: &[Result<Ty, usize>],
            span: Span,
        ) -> bool {
            let map = self.fresh_for(&c.0);
            let inst = |t: &Ty| t.substitute(&map).with_self(recv);
            if self.unify(&inst(&c.1), recv, span).is_err() {
                return false;
            }
            if c.2.params.len() != atys.len() {
                return false;
            }
            for (p, t) in c.2.params.iter().zip(atys) {
                let pty = self.resolve(&inst(&p.ty));
                let ok = match t {
                    Ok(t) => self.unify(&pty, t, span).is_ok(),
                    Err(arity) => match &pty.kind {
                        TyKind::Fn(ps, _) => ps.len() == *arity,
                        TyKind::Meta(_) => true,
                        _ => false,
                    },
                };
                if !ok {
                    return false;
                }
            }
            true
        }

        /// The signature of `m` in a trait the receiver's built-in type
        /// conforms to (`1.cmp(2)`).
        fn builtin_sig(&self, recv: &Ty, m: &str) -> Option<Sig> {
            let key = head_key(recv)?;
            for (name, decl) in &self.program().decls {
                let Decl::Trait(_, sigs) = decl else { continue };
                if !builtin_conforms(name, Some(&key)) {
                    continue;
                }
                if let Some(sig) = sigs.iter().find(|s| s.name == m) {
                    return Some(sig.clone());
                }
            }
            None
        }

        /// The signature of `m` in the bound of a type parameter `recv`,
        /// with the trait's own parameters read as the bound's arguments.
        fn bound_sig(&self, recv: &Ty, m: &str) -> Option<Sig> {
            let TyKind::Named(tvar, _) = &recv.kind else {
                return None;
            };
            let bound: TraitRef = self.bound_of(tvar)?.clone();
            let Some(Decl::Trait(tg, sigs)) = self.decl(&bound.name) else {
                return None;
            };
            let sig = sigs.iter().find(|s| s.name == m)?;
            let names = tg.params.iter().map(|p| p.name.clone());
            let map: Subst = names.zip(bound.args.iter().cloned()).collect();
            let mut sig = sig.clone();
            for p in &mut sig.params {
                p.ty = p.ty.substitute(&map);
            }
            sig.ret = sig.ret.substitute(&map);
            Some(sig)
        }

        fn found_sig(&self, sig: Sig, recv: &Ty) -> Found {
            Found {
                has_self: sig.has_self,
                ty: recv.to_string(),
                is_param: self.is_type_param(recv),
                how: How::Sig(sig),
            }
        }

        /// A fresh variable for each of a declaration's type parameters.
        fn fresh_for(&mut self, generics: &Generics) -> Subst {
            let names = generics.params.iter().map(|p| p.name.clone());
            names.map(|n| (n, self.fresh_meta())).collect()
        }

        /// The bounds a declaration's parameters carry, required of `map`.
        fn require_bounds(&mut self, generics: &Generics, map: &Subst, span: Span) {
            for tp in &generics.params {
                if let Some(bound) = &tp.bound {
                    let tr = TraitRef {
                        name: bound.name.clone(),
                        args: bound.args.iter().map(|a| a.substitute(map)).collect(),
                        span: bound.span,
                    };
                    self.require_trait(tr, map[&tp.name].clone(), span);
                }
            }
        }
    }

    /// Whether two types are applications of one named type.
    fn same_head(a: &Ty, b: &Ty) -> bool {
        match (&a.kind, &b.kind) {
            (TyKind::Named(x, _), TyKind::Named(y, _)) => x == y,
            _ => false,
        }
    }

    /// The type arguments of an instantiation, in declaration order.
    fn args_of(generics: &Generics, map: &Subst) -> Vec<Ty> {
        generics
            .params
            .iter()
            .map(|p| map[&p.name].clone())
            .collect()
    }
}
