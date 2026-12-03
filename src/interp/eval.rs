//! The evaluator — YOUR file.  \[student\]
//!
//! [`eval_expr`](Interpreter::eval_expr) turns one [`Expr`] into a [`Value`], or
//! leaves evaluation early through [`Control`] (a stuck `Raise`, or a `Return`).
//! It is the heart of the interpreter and the one method you grow across the
//! milestones. Every `Expr` variant already has an arm; a variant you have not
//! reached yet is a milestone-tagged hole. To list a milestone's holes:
//!
//! ```text
//! grep -rn 'todo_m3!' src
//! ```
//!
//! To fill one in, replace its `todo_mN!(..)` with the rule's implementation,
//! destructuring the arm's `..` into the fields you need — for example
//! `Expr::Lit(lit, span) => …`. A block is just `Expr::Block`, so statement and
//! block evaluation live inside this one method; factor out a helper if you
//! like — the grader only ever calls `eval_expr`.
//!
//! Two contracts these arms must keep. A Bridger call — a function or method
//! body, and the `from` a `?` runs — is entered through
//! `Interpreter::enter_call` and left through `Interpreter::leave_call`,
//! balanced, so runaway recursion becomes a clean `RuntimeError::StackOverflow`
//! rather than aborting the process; this is the run-time call depth, separate
//! from the static nesting bound the checker enforces. And the `?` and
//! method-dispatch arms (M7, M8) read the type checker's choices from
//! `self.conversions`, keyed by an expression's span: look one up at the same
//! span the checker recorded it at (`Checker::record_conversion`), or a `?`
//! quietly passes its payload through unconverted.

use super::Interpreter;
use super::{Control, Env, Value};
use crate::ast::{
    Arm, BinOp, Decl, Expr, LambdaParam, Lit, Pattern, QArg, Query, Rel, Span, Stmt, UnOp,
};
use crate::interp::prelude::builtin_method;
use crate::interp::value::{uncomparable, List};
use crate::interp::Closure;
use crate::interp::Name;
use crate::interp::RuntimeError;
use crate::interp::Ty;
use crate::interp::TyKind;
use crate::interp::{type_of, Rc};

impl Interpreter {
    /// Evaluate `e` in environment `env`.
    pub fn eval_expr(&mut self, e: &Expr, env: &Env) -> Result<Value, Control> {
        match e {
            // ---- M1: expressions ----
            Expr::Lit(lit, span) => Self::literal(lit, span, env),
            Expr::Unary(op, expr, span) => self.unary(op, expr, span, env),
            Expr::Binary(op, expr1, expr2, span) => self.binary(op, expr1, expr2, span, env),
            Expr::Tuple(exprs, span) => self.tuple(exprs, span, env),
            Expr::List(exprs, span) => self.list(exprs, span, env),
            Expr::Proj(expr, num, span) => self.proj(expr, num, span, env),

            // ---- M2: binding ----
            Expr::Var(name, span) => self.var(name, span, env),
            Expr::Block(vec, option, span) => self.block(vec, option, span, env),

            // ---- M3: state & control ----
            Expr::If(expr1, expr2, expr3, span) => self.if_eval(expr1, expr2, expr3, span, env),
            Expr::While(expr1, expr2, span) => self.while_eval(expr1, expr2, span, env),
            Expr::For(name, expr1, expr2, span) => self.for_eval(name, expr1, expr2, span, env),
            Expr::Assign(expr1, expr2, span) => self.assign(expr1, expr2, span, env),
            Expr::Return(expr, span) => self.return_eval(expr, span, env),

            // ---- M4: functions ----
            Expr::Lambda(params, body, span) => self.lambda(params, body, span, env),
            Expr::Call(operator, args, span) => self.call(operator, args, span, env),

            // ---- M6: relations (queries go through `self.solutions`, engine.rs) ----
            Expr::Relation(rel, span) => self.relation(rel, span, env),
            Expr::ForQuery(query, expr, span) => self.for_query(query, expr, span, env),

            // ---- M7: algebraic data types ----
            Expr::Ctor(name, args, span) => self.ctor(name, args, span, env),
            Expr::Match(e, arms, span) => self.e_match(e, arms, span, env),
            Expr::Try(e, span) => self.e_try(e, span, env),

            // ---- M8: objects ----
            Expr::Struct(name, fields, span) => self.e_struct(name, fields, span, env),
            Expr::Field(stct, name, span) => self.e_field(stct, name, span, env),
            Expr::Method(stct, name, args, span) => self.e_method(stct, name, args, span, env),
        }
    }
    fn literal(lit: &Lit, _span: &Span, _env: &Env) -> Result<Value, Control> {
        Ok(match lit {
            Lit::Int(n) => Value::Int(*n),
            Lit::Bool(b) => Value::Bool(*b),
            Lit::Str(s) => Value::Str(s.clone().into()),
            Lit::Unit => Value::Unit,
        })
    }
    fn unary(&mut self, op: &UnOp, expr: &Expr, span: &Span, env: &Env) -> Result<Value, Control> {
        match op {
            UnOp::Neg => self.neg(expr, span, env),
            UnOp::Not => self.not(expr, span, env),
            UnOp::Deref => self.deref(expr, span, env),
            UnOp::Ref => self.refer(expr, span, env),
        }
    }
    fn neg(&mut self, expr: &Expr, span: &Span, env: &Env) -> Result<Value, Control> {
        let val = self.eval_expr(expr, env)?;
        match val {
            Value::Int(n) => Ok(Value::Int(n.wrapping_neg())),
            val => Err(Control::Raise(RuntimeError::TypeError {
                expected: Ty {
                    kind: TyKind::Int,
                    span: None,
                },
                found: type_of(&val),
                span: *span,
            })),
        }
    }
    fn not(&mut self, expr: &Expr, span: &Span, env: &Env) -> Result<Value, Control> {
        let val = self.eval_expr(expr, env)?;
        match val {
            Value::Bool(b) => Ok(Value::Bool(!b)),
            val => Err(Control::Raise(RuntimeError::TypeError {
                expected: Ty {
                    kind: TyKind::Bool,
                    span: None,
                },
                found: type_of(&val),
                span: *span,
            })),
        }
    }
    fn deref(&mut self, expr: &Expr, span: &Span, env: &Env) -> Result<Value, Control> {
        let val = self.eval_expr(expr, env)?;
        match val {
            Value::Ref(loc) => Ok(self.store.read(loc)),
            val => Err(Control::Raise(RuntimeError::TypeError {
                expected: Ty {
                    kind: TyKind::Ref(Rc::new(Ty {
                        kind: TyKind::Int,
                        span: None,
                    })),
                    span: None,
                },
                found: type_of(&val),
                span: *span,
            })),
        }
    }
    fn refer(&mut self, expr: &Expr, _span: &Span, env: &Env) -> Result<Value, Control> {
        let val = self.eval_expr(expr, env)?;
        Ok(Value::Ref(self.store.alloc(val)))
    }
    fn binary(
        &mut self,
        op: &BinOp,
        expr1: &Expr,
        expr2: &Expr,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        match op {
            BinOp::Add => self.arith(op, expr1, expr2, span, env),
            BinOp::Sub => self.arith(op, expr1, expr2, span, env),
            BinOp::Mul => self.arith(op, expr1, expr2, span, env),
            BinOp::Div => self.divormod(op, expr1, expr2, span, env),
            BinOp::Mod => self.divormod(op, expr1, expr2, span, env),
            BinOp::Eq => self.comp(op, expr1, expr2, span, env),
            BinOp::Ne => self.comp(op, expr1, expr2, span, env),
            BinOp::Lt => self.comp(op, expr1, expr2, span, env),
            BinOp::Le => self.comp(op, expr1, expr2, span, env),
            BinOp::Gt => self.comp(op, expr1, expr2, span, env),
            BinOp::Ge => self.comp(op, expr1, expr2, span, env),
            BinOp::And => self.logical_op(op, expr1, expr2, span, env),
            BinOp::Or => self.logical_op(op, expr1, expr2, span, env),
            BinOp::Concat => self.concat(expr1, expr2, span, env),
            BinOp::Cons => self.cons(expr1, expr2, span, env),
        }
    }
    fn arith(
        &mut self,
        op: &BinOp,
        expr1: &Expr,
        expr2: &Expr,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let left = self.eval_expr(expr1, env)?;
        let right = self.eval_expr(expr2, env)?;

        match (left, right) {
            (Value::Int(a), Value::Int(b)) => match op {
                BinOp::Add => Ok(Value::Int(a.wrapping_add(b))),
                BinOp::Sub => Ok(Value::Int(a.wrapping_sub(b))),
                BinOp::Mul => Ok(Value::Int(a.wrapping_mul(b))),
                _ => panic!(),
            },
            (left, right) => {
                let offender = if matches!(left, Value::Int(_)) {
                    &right
                } else {
                    &left
                };

                Err(Control::Raise(RuntimeError::TypeError {
                    expected: Ty {
                        kind: TyKind::Int,
                        span: None,
                    },

                    found: type_of(offender),

                    span: *span,
                }))
            }
        }
    }

    fn divormod(
        &mut self,
        op: &BinOp,
        expr1: &Expr,
        expr2: &Expr,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let val1 = self.eval_expr(expr1, env)?;
        let val2 = self.eval_expr(expr2, env)?;
        match (val1, val2) {
            (Value::Int(n1), Value::Int(n2)) => {
                println!("divormod: op={:?} n1={} n2={} span={:?}", op, n1, n2, span);
                match n2 {
                    0 => Err(Control::Raise(RuntimeError::DivByZero { span: *span })),
                    _ => match *op {
                        BinOp::Div => Ok(Value::Int(n1.wrapping_div(n2))),
                        BinOp::Mod => Ok(Value::Int(n1.wrapping_rem(n2))),
                        _ => panic!(),
                    },
                }
            }
            (left, right) => {
                let offender = if matches!(left, Value::Int(_)) {
                    &right
                } else {
                    &left
                };

                Err(Control::Raise(RuntimeError::TypeError {
                    expected: Ty {
                        kind: TyKind::Int,
                        span: None,
                    },

                    found: type_of(offender),

                    span: *span,
                }))
            }
        }
    }
    fn logical_op(
        &mut self,
        op: &BinOp,
        expr1: &Expr,
        expr2: &Expr,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let val1 = self.eval_expr(expr1, env)?;
        match val1 {
            Value::Bool(left) => {
                if matches!(op, BinOp::Or) && left {
                    return Ok(Value::Bool(true));
                }
                if matches!(op, BinOp::And) && !left {
                    return Ok(Value::Bool(false));
                }
                let val2 = self.eval_expr(expr2, env)?;
                match val2 {
                    Value::Bool(right) => match *op {
                        BinOp::And => Ok(Value::Bool(left && right)),
                        BinOp::Or => Ok(Value::Bool(left || right)),
                        _ => panic!(),
                    },
                    val2 => Err(Control::Raise(RuntimeError::TypeError {
                        expected: Ty {
                            kind: TyKind::Bool,
                            span: None,
                        },
                        found: type_of(&val2),
                        span: *span,
                    })),
                }
            }
            val1 => Err(Control::Raise(RuntimeError::TypeError {
                expected: Ty {
                    kind: TyKind::Bool,
                    span: None,
                },
                found: type_of(&val1),
                span: *span,
            })),
        }
    }
    fn comp(
        &mut self,
        op: &BinOp,
        expr1: &Expr,
        expr2: &Expr,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let val1 = self.eval_expr(expr1, env)?;
        let val2 = self.eval_expr(expr2, env)?;
        match (val1, val2) {
            (Value::Int(n1), Value::Int(n2)) => match *op {
                BinOp::Eq => Ok(Value::Bool(n1 == n2)),
                BinOp::Ne => Ok(Value::Bool(n1 != n2)),
                BinOp::Lt => Ok(Value::Bool(n1 < n2)),
                BinOp::Le => Ok(Value::Bool(n1 <= n2)),
                BinOp::Gt => Ok(Value::Bool(n1 > n2)),
                BinOp::Ge => Ok(Value::Bool(n1 >= n2)),
                _ => panic!(),
            },
            (val1, val2) => {
                let mut uncomp = uncomparable(&val1);
                if uncomp.is_none() {
                    uncomp = uncomparable(&val2);
                }
                if let Some(found) = uncomp {
                    return Err(Control::Raise(RuntimeError::NotComparable {
                        found,
                        span: *span,
                    }));
                }
                match *op {
                    BinOp::Eq => Ok(Value::Bool(val1 == val2)),
                    BinOp::Ne => Ok(Value::Bool(val1 != val2)),
                    _ => {
                        let offender = if matches!(val1, Value::Int(_)) {
                            &val2
                        } else {
                            &val1
                        };

                        Err(Control::Raise(RuntimeError::TypeError {
                            expected: Ty {
                                kind: TyKind::Int,
                                span: None,
                            },

                            found: type_of(offender),

                            span: *span,
                        }))
                    }
                }
            }
        }
    }
    fn cons(
        &mut self,
        expr1: &Expr,
        expr2: &Expr,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let val1 = self.eval_expr(expr1, env)?;
        let tail_val = self.eval_expr(expr2, env)?;
        let Value::List(tail_list) = tail_val else {
            return Err(Control::Raise(RuntimeError::TypeError {
                expected: Ty {
                    kind: TyKind::List(Rc::new(Ty {
                        kind: TyKind::Int,
                        span: None,
                    })),
                    span: None,
                },
                found: type_of(&tail_val),
                span: *span,
            }));
        };
        Ok(Value::List(List::cons(val1, tail_list)))
    }
    fn concat(
        &mut self,
        expr1: &Expr,
        expr2: &Expr,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let val1 = self.eval_expr(expr1, env)?;
        let val2 = self.eval_expr(expr2, env)?;
        match (val1.clone(), val2.clone()) {
            (Value::List(list1), Value::List(list2)) => Ok(Value::List(list1.concat(&list2))),
            (Value::Str(s1), Value::Str(s2)) => Ok(Value::Str(format!("{s1}{s2}").into())),
            (_, _) => {
                let offender = if matches!(val1, Value::List(_)) || matches!(val1, Value::Str(_)) {
                    &val2
                } else {
                    &val1
                };

                let nonoffendor =
                    if (matches!(val1, Value::List(_)) || matches!(val1, Value::Str(_))) {
                        &val1
                    } else if (matches!(val2, Value::List(_)) || matches!(val2, Value::Str(_))) {
                        &val2
                    } else {
                        &Value::List(List::nil())
                    };

                Err(Control::Raise(RuntimeError::TypeError {
                    expected: type_of(nonoffendor),

                    found: type_of(offender),

                    span: *span,
                }))
            }
        }
    }
    fn tuple(&mut self, exprs: &Vec<Expr>, _span: &Span, env: &Env) -> Result<Value, Control> {
        let mut list = Vec::new();
        for expr in exprs {
            list.push(self.eval_expr(expr, env)?)
        }
        Ok(Value::Tuple(Rc::from(list)))
    }
    fn list(&mut self, exprs: &[Expr], _span: &Span, env: &Env) -> Result<Value, Control> {
        let mut overall_list = List::nil();
        for e in exprs.iter() {
            let val = self.eval_expr(e, env)?;
            let list = List::cons(val, List::nil());
            overall_list = overall_list.concat(&list);
        }
        Ok(Value::List(overall_list))
    }
    fn proj(&mut self, expr: &Expr, num: &u32, span: &Span, env: &Env) -> Result<Value, Control> {
        let ind = *num as usize;
        let val = self.eval_expr(expr, env)?;
        match val {
            Value::Tuple(list) => match num {
                n if *n >= list.len().try_into().expect("usize exceeds u32 max value") => {
                    Err(Control::Raise(RuntimeError::NoSuchField {
                        field: n.to_string().clone(),
                        span: *span,
                    }))
                }
                _ => Ok(list[ind].clone()),
            },
            _ => Err(Control::Raise(RuntimeError::NoSuchField {
                field: num.to_string().clone(),
                span: *span,
            })),
        }
    }
    fn var(&mut self, name: &str, span: &Span, env: &Env) -> Result<Value, Control> {
        match env.lookup(name) {
            Some(value) => Ok(value),
            None => Err(Control::Raise(RuntimeError::UnboundVariable {
                name: name.to_owned(),
                span: *span,
            })),
        }
    }
    fn block(
        &mut self,
        vec: &Vec<Stmt>,
        option: &Option<Box<Expr>>,
        _span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let mut env = env.clone();

        for stmt in vec {
            match stmt {
                Stmt::Let(name, _option, expr, _span) => {
                    let value = self.eval_expr(expr, &env)?;
                    env = env.extend(name.clone(), value);
                }
                Stmt::Expr(expr) => {
                    self.eval_expr(expr, &env)?;
                }
            }
        }

        match option {
            Some(expr) => self.eval_expr(expr, &env),
            None => Ok(Value::Unit),
        }
    }
    fn if_eval(
        &mut self,
        expr1: &Expr,
        expr2: &Expr,
        expr3: &Option<Box<Expr>>,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let val1 = self.eval_expr(expr1, env)?;
        match val1 {
            Value::Bool(true) => self.eval_expr(expr2, env),
            Value::Bool(false) => match expr3 {
                Option::Some(expr3_unwrapped) => self.eval_expr(expr3_unwrapped, env),
                Option::None => Ok(Value::Unit),
            },
            _ => Err(Control::Raise(RuntimeError::TypeError {
                expected: Ty {
                    kind: TyKind::Bool,
                    span: None,
                },
                found: type_of(&val1),
                span: *span,
            })),
        }
    }

    fn while_eval(
        &mut self,
        expr1: &Expr,
        expr2: &Expr,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let mut val1 = self.eval_expr(expr1, env)?;
        match val1 {
            Value::Bool(mut b) => {
                while b {
                    self.eval_expr(expr2, env)?;
                    val1 = self.eval_expr(expr1, env)?;
                    b = match val1 {
                        Value::Bool(b) => b,
                        _ => {
                            return Err(Control::Raise(RuntimeError::TypeError {
                                expected: Ty {
                                    kind: TyKind::Bool,
                                    span: None,
                                },
                                found: type_of(&val1),
                                span: *span,
                            }))
                        }
                    }
                }
                Ok(Value::Unit)
            }
            _ => Err(Control::Raise(RuntimeError::TypeError {
                expected: Ty {
                    kind: TyKind::Bool,
                    span: None,
                },
                found: type_of(&val1),
                span: *span,
            })),
        }
    }

    fn for_eval(
        &mut self,
        name: &Name,
        expr1: &Expr,
        expr2: &Expr,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let val1 = self.eval_expr(expr1, env)?;
        match val1 {
            Value::List(list) => {
                for element in &list {
                    let new_env = env.extend(name.clone(), element.clone());
                    self.eval_expr(expr2, &new_env)?;
                }
                Ok(Value::Unit)
            }
            _ => Err(Control::Raise(RuntimeError::TypeError {
                expected: Ty {
                    kind: TyKind::List(Rc::new(Ty {
                        kind: TyKind::Int,
                        span: None,
                    })),
                    span: None,
                },
                found: type_of(&val1),
                span: *span,
            })),
        }
    }

    fn assign(
        &mut self,
        expr1: &Expr,
        expr2: &Expr,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let val1 = self.eval_expr(expr1, env)?;
        match val1 {
            Value::Ref(loc) => {
                let val2 = self.eval_expr(expr2, env)?;
                self.store.write(loc, val2);
                Ok(Value::Unit)
            }
            _ => Err(Control::Raise(RuntimeError::TypeError {
                expected: Ty {
                    kind: TyKind::Ref(Rc::new(Ty {
                        kind: TyKind::Int,
                        span: None,
                    })),
                    span: None,
                },
                found: type_of(&val1),
                span: *span,
            })),
        }
    }

    fn return_eval(&mut self, expr: &Expr, _span: &Span, env: &Env) -> Result<Value, Control> {
        let val1 = self.eval_expr(expr, env)?;
        Err(Control::Return(val1))
    }

    fn lambda(
        &mut self,
        params: &Vec<LambdaParam>,
        body: &Expr,
        _span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        Ok(Value::Closure(Rc::new(Closure::Bridger {
            params: (*params)
                .iter()
                .map(|l| l.name.clone())
                .collect::<Vec<String>>(),
            body: body.clone(),
            env: env.clone(),
        })))
    }

    fn call(
        &mut self,
        operator: &Expr,
        args: &Vec<Expr>,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        self.enter_call(*span)?;
        let operator_val = self.eval_expr(operator, env)?;
        let mut result;
        match operator_val {
            Value::Closure(c) => {
                let mut args_vals = Vec::new();
                for arg in args {
                    args_vals.push(self.eval_expr(arg, env)?);
                }
                match c.as_ref() {
                    Closure::Native(id) => result = Ok(self.eval_prelude(*id, args_vals, *span)?),
                    Closure::Bridger {
                        params,
                        body,
                        env: closure_env,
                    } => {
                        if params.len() == args_vals.len() {
                            let mut new_closure_env = closure_env.clone();
                            for (param, arg) in params.iter().zip(args_vals.iter()) {
                                new_closure_env =
                                    new_closure_env.extend(param.clone(), arg.clone());
                            }
                            result = self.eval_expr(body, &new_closure_env);
                        } else {
                            result = Err(Control::Raise(RuntimeError::ArityMismatch {
                                expected: params.len(),
                                found: args.len(),
                                span: *span,
                            }))
                        }
                    }
                }
            }
            Value::Relation(name) => {
                result = {
                    let query = Query {
                        name: name.clone(),
                        args: args.iter().cloned().map(QArg::Expr).collect(),
                    };
                    Ok(Value::Bool(!self.solutions(&query, *span, env)?.is_empty()))
                }
            }
            found => {
                result = Err(Control::Raise(RuntimeError::NotAFunction {
                    found: type_of(&found),
                    span: *span,
                }))
            }
        };
        result = match result {
            Result::Err(v) => match v {
                Control::Return(val) => Ok(val),
                _ => Err(v),
            },
            val => val,
        };
        self.leave_call();
        result
    }

    fn relation(&mut self, rel: &Rel, span: &Span, env: &Env) -> Result<Value, Control> {
        match rel.clone() {
            Rel::Add(query) => {
                if self.materializing {
                    return Err(Control::Raise(RuntimeError::QueryInFilter { span: *span }));
                };
                let optional_relation = env.lookup(query.name.as_str());

                match optional_relation {
                    Some(relation) => match relation {
                        Value::Relation(name) => {
                            let mut vals = vec![];
                            for arg in query.args {
                                match arg {
                                    QArg::Expr(expr) => vals.push(self.eval_expr(&expr, env)?),
                                    QArg::Hole(_) => {
                                        return Err(Control::Raise(RuntimeError::HoleInAdd {
                                            span: *span,
                                        }))
                                    }
                                };
                            }

                            match self.program().decls.get(query.name.as_str()) {
                                Some(Decl::Relation(types)) => {
                                    if types.len() != vals.len() {
                                        return Err(Control::Raise(RuntimeError::ArityMismatch {
                                            expected: types.len(),
                                            found: vals.len(),
                                            span: *span,
                                        }));
                                    }
                                }
                                _ => {
                                    return Err(Control::Raise(RuntimeError::NotARelation {
                                        name: query.name,
                                        span: *span,
                                    }))
                                }
                            }
                            self.db.add(name.as_str(), vals);
                            Ok(Value::Unit)
                        }
                        _ => Err(Control::Raise(RuntimeError::NotARelation {
                            name: query.name,
                            span: *span,
                        })),
                    },
                    None => Err(Control::Raise(RuntimeError::NoSuchField {
                        field: query.name,
                        span: *span,
                    })),
                }
            }
            Rel::Clear(name) => {
                if self.materializing {
                    return Err(Control::Raise(RuntimeError::QueryInFilter { span: *span }));
                };
                let optional_relation = env.lookup(name.as_str());
                match optional_relation {
                    Some(relation) => match relation {
                        Value::Relation(name) => {
                            self.db.clear(name.as_str());
                            Ok(Value::Unit)
                        }
                        _ => Err(Control::Raise(RuntimeError::NotARelation {
                            name,
                            span: *span,
                        })),
                    },
                    None => Err(Control::Raise(RuntimeError::NoSuchField {
                        field: name,
                        span: *span,
                    })),
                }
            }
            Rel::Solutions(query) => {
                let optional_relation = env.lookup(query.name.as_str());

                match optional_relation {
                    Some(relation) => match relation {
                        Value::Relation(_) => {
                            let mut output = vec![];
                            let sols = self.solutions(&query, *span, env)?;
                            for sol in sols {
                                // One value per distinct named hole, first
                                // appearance first: `r(?x, ?x)` is one hole.
                                let mut vals = vec![];
                                let mut seen: Vec<Name> = vec![];
                                for arg in &query.args {
                                    if let QArg::Hole(Some(name)) = arg {
                                        if !seen.iter().any(|n| n == name) {
                                            seen.push(name.clone());
                                            if let Some(val) = sol.get(name) {
                                                vals.push(val.clone());
                                            }
                                        }
                                    }
                                }
                                let part = if vals.is_empty() {
                                    Value::Unit
                                } else if vals.len() == 1 {
                                    vals[0].clone()
                                } else {
                                    Value::Tuple(Rc::from(vals))
                                };
                                output.push(part)
                            }
                            Ok(Value::List(output.into()))
                        }
                        _ => Err(Control::Raise(RuntimeError::NotARelation {
                            name: query.name,
                            span: *span,
                        })),
                    },
                    None => Err(Control::Raise(RuntimeError::NoSuchField {
                        field: query.name,
                        span: *span,
                    })),
                }
            }
            Rel::Query(query) => {
                let optional_relation = env.lookup(query.name.as_str());

                match optional_relation {
                    Some(relation) => match relation {
                        Value::Relation(_) => {
                            let sols = self.solutions(&query, *span, env)?;
                            if !sols.is_empty() {
                                Ok(Value::Bool(true))
                            } else {
                                Ok(Value::Bool(false))
                            }
                        }
                        _ => Err(Control::Raise(RuntimeError::NotARelation {
                            name: query.name,
                            span: *span,
                        })),
                    },
                    None => Err(Control::Raise(RuntimeError::NoSuchField {
                        field: query.name,
                        span: *span,
                    })),
                }
            }
        }
    }

    fn for_query(
        &mut self,
        query: &Query,
        expr: &Expr,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        let sols = self.solutions(query, *span, env)?;

        for sol in sols {
            let mut new_env = env.clone();
            sol.iter()
                .for_each(|(n, v)| new_env = new_env.extend(n.clone(), v.clone()));
            self.eval_expr(expr, &new_env)?;
        }

        Ok(Value::Unit)
    }

    fn ctor(
        &mut self,
        name: &Name,
        args: &Vec<Expr>,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        // Ctor decides what its name means before it runs the arguments.

        // With no arguments, a name that is Int, Bool, String, or a declared type or struct is the type itself,
        // a Value::Type, which M8’s associated calls use as a receiver.

        if args.is_empty()
            && (name == "Int"
                || name == "Bool"
                || name == "String"
                || self.program.decls.contains_key(name))
        {
            return Ok(Value::Type(name.clone()));
        }

        // Any other declared name that is not a constructor is NotAFunction, with found the named type type N.

        let mut vals = vec![];

        for arg in args {
            vals.push(self.eval_expr(arg, env)?);
        }

        let mut found = false;

        for decl in self.program.decls.values() {
            if let Decl::Type(_, variants) = decl {
                for variant in variants {
                    if variant.name == *name {
                        found = true;
                        if variant.fields.len() != vals.len() {
                            return Err(Control::Raise(RuntimeError::ArityMismatch {
                                expected: variant.fields.len(),
                                found: vals.len(),
                                span: *span,
                            }));
                        }
                        break;
                    }
                }
            }
        }

        if !found {
            return if self.program.decls.contains_key(name) {
                Err(Control::Raise(RuntimeError::NotAFunction {
                    found: Ty::named(name.clone(), vec![]),
                    span: *span,
                }))
            } else {
                Err(Control::Raise(RuntimeError::UnboundVariable {
                    name: name.clone(),
                    span: *span,
                }))
            };
        }

        Ok(Value::Ctor(name.clone(), vals.into()))
    }
    fn e_match(
        &mut self,
        e: &Expr,
        arms: &Vec<Arm>,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        // The matcher is one recursive function following match(p,v).

        let val = self.eval_expr(e, env)?;

        let mut matched_optional = None;
        let mut extended_env = env.clone();
        for arm in arms {
            extended_env = env.clone();
            if let Some(bindings) = Self::match_pattern(&arm.pat, &val) {
                for binding in bindings {
                    extended_env = extended_env.extend(binding.0, binding.1)
                }
                let guard_output;
                if let Some(guard_expr) = arm.guard.clone() {
                    let guard = self.eval_expr(&guard_expr, &extended_env)?;
                    if let Value::Bool(b) = guard {
                        guard_output = b
                    } else {
                        return Err(Control::Raise(RuntimeError::TypeError {
                            expected: Ty::bool(),
                            found: type_of(&guard),
                            span: guard_expr.span(),
                        }));
                    }
                } else {
                    guard_output = true
                }

                if guard_output {
                    matched_optional = Some(arm);
                    break;
                }
            }
        }

        if let Some(matched) = matched_optional {
            self.eval_expr(&matched.body, &extended_env)
        } else {
            Err(Control::Raise(RuntimeError::NonExhaustiveMatch {
                span: *span,
            }))
        }

        // A value that does not fit is an ordinary result that sends
        // the evaluator to the next arm, and it never becomes a
        // RuntimeError.

        // Its literal arm compares the value it is given with the
        // value the literal denotes.

        // Match evaluates the scrutinee once, then tries the arms
        // in order.

        // Each arm’s bindings extend the environment at the match,
        // for that arm’s guard and body.

        // A guard that is not a Bool is TypeError { expected: Bool,
        // found, span } at the guard, with found from type_of.

        // After the last arm, the result is NonExhaustiveMatch at the
        // match.
    }

    fn match_pattern(p: &Pattern, v: &Value) -> Option<Vec<(Name, Value)>> {
        match p {
            Pattern::Wild(_) => Some(vec![]),
            Pattern::Lit(lit, _) => match v {
                Value::Bool(b) => {
                    if Lit::Bool(*b) == *lit {
                        Some(vec![])
                    } else {
                        None
                    }
                }
                Value::Int(i) => {
                    if Lit::Int(*i) == *lit {
                        Some(vec![])
                    } else {
                        None
                    }
                }
                Value::Str(s) => {
                    if Lit::Str(s.to_string()) == *lit {
                        Some(vec![])
                    } else {
                        None
                    }
                }
                Value::Unit => {
                    if Lit::Unit == *lit {
                        Some(vec![])
                    } else {
                        None
                    }
                }
                _ => None,
            },
            Pattern::Var(name, _) => Some(vec![(name.clone(), v.clone())]),
            Pattern::Ctor(name, patterns, _) => {
                if let Value::Ctor(v_name, v_values) = v {
                    if patterns.len() != v_values.len() || name != v_name {
                        return None;
                    }
                    let mut bindings = vec![];

                    for (pattern, val) in patterns.iter().zip(v_values.iter()) {
                        bindings.extend(Self::match_pattern(pattern, val)?);
                    }
                    Some(bindings)
                } else {
                    None
                }
            }
            Pattern::Tuple(patterns, _) => {
                if let Value::Tuple(vals) = v {
                    if patterns.len() != vals.len() {
                        return None;
                    }
                    let mut bindings = vec![];
                    for (pattern, value) in patterns.iter().zip(vals.iter()) {
                        bindings.extend(Self::match_pattern(pattern, value)?);
                    }
                    Some(bindings)
                } else {
                    None
                }
            }
            Pattern::List(patterns, rest_option, _) => {
                if let Value::List(list) = v {
                    if let Some(name) = rest_option {
                        if patterns.len() <= list.len() {
                            let mut bindings = vec![];
                            let mut remaining_list = list;
                            for pattern in patterns {
                                let head = remaining_list.head().unwrap();
                                remaining_list = remaining_list.tail().unwrap();
                                bindings.extend(Self::match_pattern(pattern, head)?);
                            }
                            bindings.push((name.clone(), Value::List(remaining_list.clone())));
                            Some(bindings)
                        } else {
                            None
                        }
                    } else {
                        if patterns.len() != list.len() {
                            return None;
                        }
                        let mut bindings = vec![];
                        for (pattern, value) in patterns.iter().zip(list.iter()) {
                            bindings.extend(Self::match_pattern(pattern, value)?)
                        }
                        Some(bindings)
                    }
                } else {
                    None
                }
            }
            Pattern::Cons(pattern, pattern1, _) => {
                if let Value::List(list) = v {
                    if let Some((head, tail)) = list.uncons() {
                        let mut bindings = vec![];
                        bindings.extend(Self::match_pattern(pattern, head)?);

                        bindings.extend(Self::match_pattern(pattern1, &Value::List(tail.clone()))?);

                        Some(bindings)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            Pattern::Struct(name, fields, _) => {
                if let Value::Struct(struct_name, struct_fields) = v {
                    if name == struct_name {
                        let mut bindings = vec![];
                        for field in fields {
                            let mut matched = false;
                            for struct_field in (**struct_fields).iter() {
                                if field.0 == struct_field.0 {
                                    matched = true;
                                    bindings.extend(Self::match_pattern(&field.1, &struct_field.1)?)
                                }
                            }
                            if !matched {
                                return None;
                            }
                        }
                        Some(bindings)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            Pattern::Or(pattern, pattern1, _) => {
                Self::match_pattern(pattern, v).or_else(|| Self::match_pattern(pattern1, v))
            }
        }
    }
    fn e_try(&mut self, e: &Expr, span: &Span, env: &Env) -> Result<Value, Control> {
        let val = self.eval_expr(e, env)?;
        match val.clone() {
            Value::Ctor(name, vals) => {
                // The evaluator’s Try arm changes only for an Err.

                // If conversions holds a method at the ?’s span, run its body with its parameter bound to the Err’s payload,
                // in a scope built from env.root() and between enter_call and leave_call, and return the result inside a new Err.

                // With no entry, the payload passes through unchanged, which is what a program run unchecked does.
                if name == "Err" {
                    let method = self.conversions.get(span).cloned();
                    if let Some(method) = method {
                        let scope = env
                            .root()
                            .extend(method.params[0].name.clone(), vals[0].clone());
                        self.enter_call(*span)?;
                        let result = self.eval_expr(&method.body, &scope)?;
                        self.leave_call();
                        return Err(Control::Return(Value::Ctor(
                            "Err".to_string(),
                            Rc::from([result]),
                        )));
                    }
                }
                if name == "Ok" || name == "Some" {
                    Ok(vals[0].clone())
                } else if name == "None" || name == "Err" {
                    Err(Control::Return(val))
                } else {
                    Err(Control::Raise(RuntimeError::NonExhaustiveMatch {
                        span: *span,
                    }))
                }
            }
            _ => Err(Control::Raise(RuntimeError::NonExhaustiveMatch {
                span: *span,
            })),
        }
        // Try returns the argument of an Ok or Some.

        // On a None or an Err, it raises Control::Return holding that same value, the signal your return arm uses,
        // so the enclosing function’s call handles it.

        // Any other value is NonExhaustiveMatch at the ?.
    }

    fn e_struct(
        &mut self,
        name: &Name,
        fields: &Vec<(Name, Expr)>,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        // Struct evaluates the field expressions in the order the literal writes them, before any check.

        // It then reports, at the literal, a field named twice (DuplicateField), a name whose declaration is not a struct (NotAStruct),
        // the first declared field the literal omits (MissingField), and a field the declaration lacks (NoSuchField).

        // The value holds the fields in the declaration’s order, so Pos { y: 2, x: 1 } and Pos { x: 1, y: 2 } are one value.
        let mut fields_evaled = vec![];

        for field in fields {
            fields_evaled.push((field.0.clone(), self.eval_expr(&field.1, env)?))
        }

        let mut names = vec![];

        for (name, _) in &fields_evaled {
            if names.contains(name) {
                return Err(Control::Raise(RuntimeError::DuplicateField {
                    field: name.clone(),
                    span: *span,
                }));
            } else {
                names.push(name.clone())
            }
        }

        if let Some(decl) = self.program.decls.get(name) {
            if let Decl::Struct(_gens, fields) = decl {
                let mut struct_names = vec![];
                for field in fields {
                    if !names.contains(&field.name) {
                        return Err(Control::Raise(RuntimeError::MissingField {
                            field: field.name.clone(),
                            span: *span,
                        }));
                    }
                    struct_names.push(field.name.clone())
                }

                for name in names {
                    if !struct_names.contains(&name) {
                        return Err(Control::Raise(RuntimeError::NoSuchField {
                            field: name,
                            span: *span,
                        }));
                    }
                }

                let mut result_fields = vec![];

                for name in struct_names {
                    for field in &fields_evaled {
                        if field.0 == name {
                            result_fields.push(field.clone());
                        }
                    }
                }
                Ok(Value::Struct(name.clone(), Rc::from(result_fields)))
            } else {
                Err(Control::Raise(RuntimeError::NotAStruct {
                    name: name.clone(),
                    span: *span,
                }))
            }
        } else {
            Err(Control::Raise(RuntimeError::NotAStruct {
                name: name.clone(),
                span: *span,
            }))
        }
    }
    fn e_field(
        &mut self,
        stct: &Expr,
        name: &Name,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        // Field evaluates its receiver and returns the named field.

        // A value with no such field, including any value that is not a struct, is NoSuchField at the access.
        let stct_val = self.eval_expr(stct, env)?;
        if let Value::Struct(_, fields) = stct_val {
            for field in (*fields).iter() {
                if field.0 == *name {
                    return Ok(field.1.clone());
                }
            }
            Err(Control::Raise(RuntimeError::NoSuchField {
                field: (*name).clone(),
                span: *span,
            }))
        } else {
            Err(Control::Raise(RuntimeError::NoSuchField {
                field: (*name).clone(),
                span: *span,
            }))
        }
    }
    fn e_method(
        &mut self,
        stct: &Expr,
        name: &Name,
        args: &Vec<Expr>,
        span: &Span,
        env: &Env,
    ) -> Result<Value, Control> {
        // Method evaluates the receiver, then the arguments left to right.

        // The method to run is the one conversions holds at the call’s span, if there is one, and otherwise the one methods
        // holds under the receiver’s head key, which head_key from the head module gives, and the method’s name.

        // With a method in hand:
        // A receiver that is a Value::Type makes the call an associated call.
        // A method with self called that way is NoReceiver, and one without self called on a value is NotAMethod,
        // with ty the receiver’s head key.

        // A count that differs from the method’s parameters is ArityMismatch.

        // The body runs in a scope built from env.root(), extended with self bound to the receiver when the method takes one,
        // then with each parameter. It runs between enter_call and leave_call, and a Return from it is the call’s value,
        // as your Call arm does.

        // With no method from either table, a built-in conformance answers through builtin_method, and anything else is NoSuchMethod.

        // The errors are all at the call.
        let reciever = self.eval_expr(stct, env)?;
        let mut args_evaled = vec![];
        for arg in args {
            args_evaled.push(self.eval_expr(arg, env)?)
        }
        let found_method;
        let mut optional_head_key = None;
        if let Some(method) = self.conversions.get(span) {
            found_method = method.clone();
        } else {
            let head_key = self.head_key(&reciever);
            let from_methods = match &head_key {
                Some(hk) => self.methods.get(&((*hk).clone(), (*name).clone())),
                None => None,
            };
            match from_methods {
                Some(method) => {
                    found_method = method.clone();
                    optional_head_key = head_key;
                }
                None => {
                    if let Some(id) = builtin_method(&reciever, name) {
                        args_evaled.insert(0, reciever);
                        return Ok(self.eval_prelude(id, args_evaled, *span)?);
                    }
                    return Err(Control::Raise(RuntimeError::NoSuchMethod {
                        method: (*name).clone(),
                        span: *span,
                    }));
                }
            }
        }

        match reciever {
            Value::Type(_) => {
                if found_method.has_self {
                    return Err(Control::Raise(RuntimeError::NoReceiver {
                        method: (*name).clone(),
                        span: *span,
                    }));
                }
            }
            _ => {
                if !found_method.has_self {
                    return Err(Control::Raise(RuntimeError::NotAMethod {
                        method: (*name).clone(),
                        ty: optional_head_key.unwrap(),
                        span: *span,
                    }));
                }
            }
        }

        if args_evaled.len() != found_method.params.len() {
            return Err(Control::Raise(RuntimeError::ArityMismatch {
                expected: found_method.params.len(),
                found: args_evaled.len(),
                span: *span,
            }));
        }

        let mut scope = env.root();

        if found_method.has_self {
            scope = scope.extend("self".to_string(), reciever)
        }

        for (param, arg) in found_method.params.iter().zip(args_evaled) {
            scope = scope.extend(param.name.clone(), arg)
        }

        self.enter_call(*span)?;
        let result = self.eval_expr(&found_method.body, &scope);
        let val = match result {
            Result::Err(v) => match v {
                Control::Return(val) => Ok(val),
                _ => Err(v),
            },
            val => val,
        };
        self.leave_call();

        val
    }
}

mod head {
    use crate::ast::Decl;
    use crate::interp::value::Value;
    use crate::interp::Interpreter;

    impl Interpreter {
        /// The key of `v`'s head in `self.methods`: a struct's name, the
        /// name a `Value::Type` carries, the type that declares a
        /// constructor, or a built-in head ("Int", "Bool", "String", "()",
        /// "[]"). A tuple, reference, closure, or relation has no head.
        pub fn head_key(&self, v: &Value) -> Option<String> {
            let key = match v {
                Value::Struct(n, _) | Value::Type(n) => n.clone(),
                Value::Ctor(c, _) => self.declaring_type(c)?,
                Value::Int(_) => "Int".to_string(),
                Value::Bool(_) => "Bool".to_string(),
                Value::Str(_) => "String".to_string(),
                Value::Unit => "()".to_string(),
                Value::List(_) => "[]".to_string(),
                _ => return None,
            };
            Some(key)
        }

        /// The name of the `type` declaration with a constructor `c`.
        fn declaring_type(&self, c: &str) -> Option<String> {
            let declares = |d: &Decl| match d {
                Decl::Type(_, vs) => vs.iter().any(|x| x.name == c),
                _ => false,
            };
            let (name, _) = self.program.decls.iter().find(|(_, d)| declares(d))?;
            Some(name.clone())
        }
    }
}
