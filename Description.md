```
$ cat calc.brg
type Calc = Num(Int) | Add(Calc, Calc) | Div(Calc, Calc);

fn result(e: Calc) -> Result<Int, String> = match e {
    Num(n) => Ok(n),
    Add(l, r) => Ok(result(l)? + result(r)?),
    Div(l, r) => {
        let d = result(r)?;
        if d == 0 { Err("divide by zero") } else { Ok(result(l)? / d) }
    },
};

fn main() {
    println(result(Add(Num(1), Div(Num(8), Num(2)))));
    println(result(Div(Num(1), Add(Num(0), Num(0)))));
}

$ cargo run -q --features m7 -- calc.brg
Ok(5)
Err("divide by zero")
```

```
$ cat gap.brg
type Calc = Num(Int) | Add(Calc, Calc) | Div(Calc, Calc);

fn size(e: Calc) -> Int = match e {
    Num(_) => 1,
    Add(l, r) => 1 + size(l) + size(r),
};

fn main() {
    println("start");
    println(size(Num(1)));
}

$ cargo run -q --features m7 -- gap.brg
  × match is not exhaustive
   ╭─[gap.brg:3:27]
 2 │
 3 │ fn size(e: Calc) -> Int = match e {
   ·                           ────┬────
   ·                               ╰── here
 4 │     Num(_) => 1,
   ╰────
```

# Concept questions
A few sentences each, in your own words. These are about the code you wrote. Point at your own implementation where a question asks you to, rather than repeating the textbook's answers.

**calc.brg (above) prints Err("divide by zero") for Div(Num(1), Add(Num(0), Num(0))). Trace that call through your code: which arm of the match runs at each level, what your matcher binds, and what your Try arm does when result(r)? sees an Ok. Then explain how a failing ? leaves the enclosing function: what your evaluator raises, and which part of your earlier code turns it into the function's result.**

The match calls reach my e_match function in eval.rs. The scrutinee is `Div(Num(1), Add(Num(0), Num(0)))`. My code then iterates through the arms checking for a match. When it reaches `Div(l, r)`, it matches, causing the body of the that arm to run with the bindings `l = Num(1)`, `r = Add(Num(0), Num(0))`. The body then calls `result` on `r`. `r` matches to `Add(l, r)`, which binds `l = Num(0)`, `r = Num(0)`. These are both put through `result` which gives `Ok(0)` for both. The `?` activates my try arm in eval.rs which calls `e_try`. Because the constructor's name for both results are `"Ok"`, the try simply returns a cloned version of the inner value (which is `0` for both). `0 + 0 = 0`, so the outer `result(r)` returns `Ok(0)`. The `?` then unwraps the `0` and `d` is bound to `0`. The proceeding if check resolves to true, meaning the first branch is taken. This branch returns `Err("divide by zero")` for `result(Div(Num(1), Add(Num(0), Num(0))))`.

A failing ? raises `Err(Control::Return(val))` in `e_try`. This immediately causes the result of `result` to be the error (which is `Err("divide by zero")` in the case of `result` in `calc.brg`)


**gap.brg (above) is rejected before it runs, although main never builds a Div. Show what your normalize produces for each arm of size, what your signature returns for Calc, and how covers concludes that a value escapes every row. Why must signature return None for Int, and what would go wrong if it returned the literals that appear in the arms?**

Normalize:

`Num(_)` -> `Pat::Con(Con::Ctor("Num"), vec![Pat::Wild])`

`Add(l, r)` -> `Pat::Con(Con::Ctor("Add"), vec![Pat::Wild, Pat::Wild])`

My signature returns 
```
Some(
    vec![
        (Con::Ctor("Num"), vec![
            Ty{kind: TyKind::Int, span: ..}
            ]), 
        (Con::Ctor("Add"), vec![
            Ty{kind: TyKind::Named("Calc", vec![]), span: ..}, 
            Ty{kind: TyKind::Named("Calc", vec![]), span: ..}]), 
        (Con::Ctor("Div"), vec![
            Ty{kind: TyKind::Named("Calc", vec![]), span: ..}, 
            Ty{kind: TyKind::Named("Calc", vec![]), span: ..}])
        ]
    )
```
In `covers`, the matrix for the match in `size` ends up looking like this:
```
[
    [Pat::Con(Con::Ctor("Num"), vec![Pat::Wild])],
    [Pat::Con(Con::Ctor("Add"), vec![Pat::Wild, Pat::Wild])]
]
```
It then calls `useful` with that matrix as `rows`, `&[Pat::Wild]` for `q`, `[Ty{kind: TyKind::Named("Calc", vec![]), span: ..}]` for `tys`, and the `signature` fn for `sig`. `useful` then opens the signature, and goes through each constructor seeing if `&[Pat::Wild]` would be useful as a match for that constructor. `covers` would then return the not of that. When `useful` hits the `Div(Calc, Calc)` it would consider `&[Pat::Wild]` to be useful and therefore find that the match function doesn't cover all cases.

Int has no constructors, therefore it can only be caught with a wild or a variable. For signature of Int to return the literals that appear in the arms, it would have to return all possible int literals, which would be crazy.

**match (Some(1), true) { (None, _) => 0, (_, false) => 1 } is not exhaustive, but neither column alone has a missing constructor. Name a value that escapes both arms, and explain how the usefulness test finds the gap by looking at the two columns together. Then explain why your is_exhaustive leaves out a guarded arm, using match Err("no") { Ok(n) if n > 0 => n, Ok(_) | Err(_) => 0 }.**

`(Some(1), true)` would escape both arms.

The usefulness test would try all combinations to see if a wild at the end would be useful. When it reaches the `(Some(1), true)` combination, it would find the wild to be useful.

My `is_exhaustive` leaves out guards because determining if guarded arms are exhaustive is an impossible problem. In `match Err("no") { Ok(n) if n > 0 => n, Ok(_) | Err(_) => 0 }`, the guarded arm is ignored, and the `Ok(_) | Err(_) => 0` arm is used to check for exhaustiveness.

**match (1, 2) { (a, a) => a, _ => 0 } is NonLinearPattern and match Some(1) { Some(a) | None => 0 } is OrPatternBindings. Point at where your check_pattern catches each one. Why does Bridger reject a repeated variable instead of reading it as an equality test, and why must both sides of an | bind the same names at the same types?**

In my `check_pattern` fn, a top-level mutable map of bindings is kept. In `(a, a)`, the first `a` would get added to that map in `Pattern::Var`. When the `Pattern::Var` arm is called again for the second `a`, the name would already be in the map, so `NonLinearPattern` would be raised. My `Pattern::Or` branch creates a seperate list of bindings for each side. Once both sides have been evaluated, it makes sure that there are no names bound in one that aren't bound in the other and it makes sure the bindings to those names match, otherwise, it raises `OrPatternBindings`.

Bridger rejects a repeated variable to maintain linearity, allowing for disjoint unions.

Both sides of | must bind the same names to the same types because the right side of the => needs a consistent set of bindings to be checked properly.

**A rule filter that reaches a recursive function is Recursive, yet a guard may reach one: match 1 { k if false and up(k) => 0, _ => 1 } is accepted, where up calls itself. Explain why the two places are treated differently, and how your check_guards reuses your M6 purity judgment while allowing recursion. How does your code build the witness [ping, println] for a guard that calls ping, which prints?**

The two places are treated differently because if a rule has an infinite recurse, that hangs the engine, while if a match guard has an infinite recurse, that just causes the user's code to hang. 

The `witness_in` fn (used by both filters and guards) doesn't check for recursion, it just finds an effect and returns the witness to that effect if found, which is important for both filters and guards. 

`witness_in` takes a list of impure functions (which includes `println`), and their witnesses. `ping` would be included in that list (after prior code discovers `println` in `ping`), and when `witness_in` is called on the guard, it would see `ping` in both the guard and the impure list and report a witness that includes `ping` and `ping`'s own witness (`println`), giving `[ping, println]`

# How you implemented it
**Walk through your matcher from start to finish: one sentence per kind of pattern, saying how it decides whether the value fits and what it binds. Say how your :: and ...rest arms keep the tail shared, and how your | arm tries its sides. Naming the provided tools you used (Value::Ctor, List::uncons, Pattern::binders, type_of, Control) is encouraged.**

Matcher:

Pattern::Wild arm: always fits; return an empty binding list.

Pattern::Lit arm: check if the value is the cooresponding lit, if so, empty binding list.

Pattern::Var arm: always fits; bind the value to the name of the var.

Pattern::Ctor arm: if the value is a constructor of the same type, match the patterns of the arguments then return all the bindings bound by that.

Pattern::Tuple arm: if the value is a tuple of the same length, collect the bindings of the elements.

Pattern::List arm: if the value is a list, check whether a ...rest is provided, if so, confirm there are less than or equal patterns before the ...rest than are actually in the list, then match all the patterns before the ...rest, then match the ...rest, then return all the bindings that resulted from that, if ...rest isn't provided, confirm the list is the same length as the number of patterns in the list pattern, then match them all and return all the bindings.

Pattern::Cons arm: first check the value is a list, then check the list can be unconsed into a head and tail, then match the head to the first pattern and the tail to the second pattern.

Pattern::Struct arm: unimplemented (m8 code)

Pattern::Or arm: first try matching the value to the first pattern, if that fails, try matching the value to the second pattern


My :: and ...rest arms keep the tail shared by using provided uncons and tail functions of the List type.

I already described how the | arm tries its sides.

Tools I used: Value::Ctor, List::uncons, List::tail

**Describe your checker's Match and Try arms: how you check each arm on its own copy of the context, when you call is_exhaustive, and how ? decides between TryInNonCarrierFunction, TryInLambda, and a Mismatch of error types.**

checker's Match and Try arms:

    how I check each arm on its own copy of the context: 

    `check_pattern` creates its own copy of ctx which is used only for the filter and body of that arm

    when I call is_exhaustive: 

    after checking every arm individually; if not exhaustive, report NonExhaustiveMatch

    how ? decides between TryInNonCarrierFunction, TryInLambda, and a Mismatch of error types:

    If the return type doesn't unify with a carrier that matches the wrapper, then we check if it is in a lambda, if so, TryInLambda, otherwise, TryInNonCarrierFunction. If the return type is a Meta, call note_try_pinned(id) on that meta, which can later cause TryInLambda in the Expr::Lambda arm if the lambda_ret happens to be a meta of the same id. 

**Point out anything that was tricky, a bug you fixed, or a design choice you made. If you used an assistant, say what you had it do and how you checked its work.**

One thing that was tricky was figuring out what the purpose of each helper function was. My assistant guided me through every code addition when I got stuck or was confused by the language of the textbook. The assistant also helped fix rust compilation issues. I checked its work by successfully compiling the code.
