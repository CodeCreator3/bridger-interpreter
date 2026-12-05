```
$ cat media.brg
struct Book { title: String, pages: Int }
struct Song { title: String, secs: Int }

trait Describe { fn describe(self) -> String; }

impl Book {
    fn new(title: String, pages: Int) -> Self =
        Book { title: title, pages: pages };
}
impl Describe for Book {
    fn describe(self) -> String =
        self.title ++ ", " ++ to_string(self.pages) ++ " pp.";
}
impl Describe for Song {
    fn describe(self) -> String =
        self.title ++ " (" ++ to_string(self.secs) ++ " s)";
}

fn catalogue<T: Describe>(xs: [T]) -> [String] =
    map(xs, |x: T| x.describe());

fn main() {
    println(catalogue([Book.new("Dune", 412), Book.new("Emma", 474)]));
    println(catalogue([Song { title: "Blue", secs: 191 }]));
}

$ cargo run -q --features m8 -- media.brg
["Dune, 412 pp.", "Emma, 474 pp."]
["Blue (191 s)"]
```

```
struct Pos { x: Int, y: Int }
type Light = Red | Amber | Green;

impl Pos {
    fn zero() -> Pos = Pos { x: 0, y: 0 };
    fn sum(self) -> Int = self.x + self.y;
    fn shift(self, d: Int) -> Self = Pos { x: self.x + d, y: self.y + d };
}
impl Light {
    fn advance(self) -> Light =
        match self { Red => Green, Green => Amber, Amber => Red };
}
```
```
struct Log { lines: [String] }

trait Record<T> { fn record(self, x: T) -> Log; }

impl Record<String> for Log {
    fn record(self, x: String) -> Log = Log { lines: self.lines ++ [x] };
}
impl Record<Int> for Log {
    fn record(self, x: Int) -> Log = self.record("#" ++ to_string(x));
}

fn main() {
    let l = Log { lines: [] }.record("start").record(7);
    println(l.lines);
}
```
```
struct NotFound { key: String }
type AppError = Missing(String) | TooBig(Int);

impl From<NotFound> for AppError {
    fn from(e: NotFound) -> Self = Missing(e.key);
}

fn lookup(k: String) -> Result<Int, NotFound> =
    if k == "a" { Ok(40) } else if k == "b" { Ok(2) }
    else { Err(NotFound { key: k }) };

fn add(j: String, k: String) -> Result<Int, AppError> {
    let s = lookup(j)? + lookup(k)?;
    if s > 100 { Err(TooBig(s)) } else { Ok(s) }
}

fn main() {
    println(add("a", "b"));
    println(add("a", "z"));
}
```

# Concept questions
A few sentences each, in your own words. These are about the code you wrote. Point at your own implementation where a question asks you to, rather than repeating the textbook's answers.

**In media.brg (above), the one call x.describe() inside catalogue runs Book's method during the first call and Song's during the second. Trace how your evaluator's Method arm picks the body each time: what head key it computes, which table it looks in, and how it builds the body's scope. Then explain why Book.new("Dune", 412) is accepted while Pos.sum() is NoReceiver. Why does the body's scope start from env.root() and not from the caller's environment?**

my `e_method` function evaluates `x` to Value::Struct in both cases, just with different names and parameters. It passes that reciever to `head_key` which gives the key for that specific struct type. It then gets the specific method we are trying to call from `methods.get` by passing in the head key and the name of the method. It then builds the scope by calling `env.root()`, then iterating over the fields of the found method and the arguments from the struct and binding cooresponding fields and args. 

`sum` has self as it's first argument, so it needs to be called on a struct, not a type.

It doesn't start from the callers environment because methods are only supposed to have access to preludes, top-level fns, struct fields, and method parameters, not variables from the caller's environment.

**When media.brg's checker meets x.describe(), x has type T, which has no impl. Explain how your Method arm still finds describe and its result type, and what changes when impl Describe for Song becomes impl Song. Why is a call such as T.describe(), with the type parameter itself as the receiver, rejected as TypeParamCall?**

To find a method, `find_method` is called. When the method isn't found in `impl_methods` or `builtin_sig`, `bound_sig` is called. `bound_sig` determines that `T` has the `Describe` trait and is able to get the signatures of the methods in that trait, which gives the signature of the method that is being searched for.

When its `impl Song`, the impl no longer implements the `Describe` interface; therefore, there is no promise that it implements `describe`; therefore, Songs can't be used as inputs to `catalogue` which requires that promise.

A type parameter has no head at runtime; therefore, the evaluator would not know what method to call.

**The chapter's Log example implements Record<String> and Record<Int>, and Log { lines: [] }.record("start").record(7) prints ["start", "#7"] when checked but ["start", 7] when run unchecked. Both calls have the head Log and the name record. Explain what the checker records, where your evaluator's Method arm reads it, and why the unchecked run takes the other path. What does this say about whether dispatch by head alone determines the method?**

The checker records the correct implementations for the types. With the checker, the string goes under the string record method and the int goes under the int record method (which gives `"#7"`). However, without type checking, they would both just use the String implementation. x would get bound to 7 with no type checking and we would end up with `["start", 7]`. 

The method arm reads the record in `self.conversions` to find the specific method chosen by the checker.

The unchecked run doesn't find the method in `self.conversions`, so it gets the head key from the reciever and gets a method from the head that matches the name of the method trying to be called.

Dispatch by head alone can't always find the method because sometimes there are multiple implementations with the same method.

**In the chapter's ? example, add("a", "z") prints Err(Missing("z")). Trace what your checker's Try arm does with lookup(k)?, whose error type is NotFound inside a function returning Result<Int, AppError>, and what your evaluator's Try arm does with the Err. Why does the same program run unchecked print Err(NotFound { key: "z" }), and why must nothing be recorded when the two error types already agree?**

My try arm first evaluates the thing being tried, which is `Err(Missing("z"))`. Because its a contructor named "Err" and there is a conversion marked at the span by the checker, my try arm produces `Err(Control::Return(Err(Missing("z"))))` which sends it out of add and into main. NotFound isn't an AppError, but because there is an implementation of `From` to convert NotFound to Missing (which is an AppError), the program is accepted.

When unchecked, the conversion span is never logged by check.rs. Because of this, the `Err(NotFound { key: "z" })` is never converted to `Err(Missing("z"))`.

When the two error types agree, there is no reason to make a conversion, so no conversion span needs to be recorded.

**A rule filter that calls same(b).describe(), where same returns its Book argument and b is a generator variable over a relation of books, is rejected as impure when Song's describe prints, although Book's has no effect. Writing b.describe() is accepted. Explain both results through the callee keys your purity walk gets from calls::method_callee, and say how your code builds the witness. Why is the purity judgment coarser here than the checker, which knows that same(b) has type Book?**

My purity judgement calls `calls::method_callee` which gives `"Book.describe"` for `b.describe`, but just `".describe"` for `same(b).describe()`. The `".describe"` key is part of `impures`, while `"Book.describe"` is not part of that set.

To build the witness, my code does a fixed point search through keys to determine which are impure. It gets all the keys in the program, then for each key gets all methods. If the method has effects or calls another method/function that is impure, it will be added to impures with its key put into whatever witness was found (if it was a method/function call, otherwise its just a single-element list with it's key).

The purity judgement is coarser because it just runs on declarations, which is cheaper, but coarser (errs toward rejection).

# How you implemented it
**Walk through your evaluator's Struct, Field, and Method arms: the order in which each evaluates its parts and makes its checks, and how Struct arrives at declaration order. Naming the provided tools you used (Value::Struct, Value::Type, head_key, builtin_method, enter_call/leave_call) is encouraged.**

Struct:

1. evaluate all fields

2. iterate over all fields checking for duplicates

3. check that the struct name actually cooresponds to a declared struct and get the fields of that struct

4. if a field is missing from the struct literal, report `MissingField`

5. if a field from the struct literal is not present in the struct declaration, report `NoSuchField`

6. for each field of the declaration (in field declaration order), the cooresponding struct literal field is pushed into the value array for the fields of the final struct

7. output a struct value (`Value::Struct`) with the name given by the expression and the fields from step 6

Field:

1. evaluate the struct

2. get the fields from the struct (if its not a struct, report `NoSuchField`)

3. for each field, if the name matches the queried name, return that field's value

4. if no match occured, `NoSuchField`

Method:

1. evaluate the reciever

2. evaluate all arguments

3. if there is a conversion at that span, save that as the method

4. if no conversion:

4a: call `head_key` on the reciever

4b: if `head_key` returned a key, find the method for that key and the method name that is being searched for

4c: if a method was found from that search, save that as the method and save the key that was used

4d: if a method wasn't found from the search, check `builtin_method`

4e: if an id is found from `builtin_method`, put the reciever at the start of the list of evaluated arguments, then call `eval_prelude` and return that

4f: if it wasn't found from the original search or from `builtin_method`, return `NoSuchMethod`

5. check whether the method requires self. If it does and the reciever is a type (`Value::Type`), `NoReceiver`. If it doesn't and the reciever isn't a type, `NotAMethod`.

6. check the arities of the provided arguments and the found method

7. create a fresh scope from `env.root()`

8. if the found method has self, bind the reciever as "self"

9. extend the scope for each found method parameter, provided argument pair

10. call `enter_call`

11. eval the method body with the scope

12. collect a return value if it exists

13. call `leave_call`

14. return the evaluated value

**Describe your checker's Struct, Field, and Method arms: how you use instantiate_struct and Ty::substitute to check a generic struct's fields, how the Method arm decides what its receiver is, and how it tells FieldNotMethod from NoSuchMethod.**

Struct:

1. first check struct_decl for the struct's name

2. if not found, check all declarations for the name, if found here, return `NotAStruct`, otherwise `UnknownType`

3. check for duplicates in the fields

4. check the fields for fields that don't exist in the found method

5. call `instantiate_struct` on the found struct to get it's type and variables for its parameters

6. for each field, check its type to make sure it matches with the cooresponding type from the found struct (substituted with the map from step 5)

7. output the type from `instantiate_struct`

Field:

1. check the type of the reciever

2. resolve the reciever

3. if the reciever is an unsolved inference variable, return `undetermined` at the span

4. if its not a meta or named, `FieldOfNonStruct`

5. If it is named, but the name is not found in `struct_decl`, `FieldOfNonStruct`

6. for a found name, first create a generics map

7. iterate over the fields, if one of the fields matches the quieried fields, return that type (substituded through the generics map)

8. if no match was found, `NoSuchField`

Method:

1. store the name of the reciever

2. if the name is in `type_params`, `TypeParamCall`

3. check the reciever

4. call `type_receiver` on the name of the reciever to get the resolved reciever type. If `type_receiver` worked, store true for `is_associated`, otherwise resolve the reciever manually and store false for `is_associated`

5. if the reciever is meta, return `undetermined` at the span

6. call `find_method` on the resolved type and method name. If a method is found take A path, if not take B path

A7. check for `NoReceiver` and `NotAMethod` based on `is_self` and `is_associated`

A8. get the method signature from `method_sig`

A9. `ArityMismatch` for a mismatch of arguments and params in the signature

A10. check all the args against the params

A11. return the result type from the signature

B7. check for a field of the same name as the tried method name

B8. if one is found, report `FieldNotMethod`

B9. report `NoSuchMethod`

**Describe how you extended your purity walk and check_guards: which new forms only descend, how a method key joins your impurity fixpoint and recursion check, and where is_prelude_fn comes in.**

Struct and Field only descend because they are pure expressions so long as their sub expressions are.

For the fixed-point walk, I iterate over every key and for each key I iterate over every method body checking purity. If a method or try is found in the purity check, check the impure set for that method/try key from `method_callee`.

The check_guards function now checks all method bodies for match calls as well.

I never needed to use is_prelude_fn to get my implementation to pass all tests.

**Point out anything that was tricky, a bug you fixed, or a design choice you made. If you used an assistant, say what you had it do and how you checked its work.**

It was tricky to figure out how to get the properly resolved reciever in T_Method. I used an assistant to point me in the right direction only when I was stuck. I was having an issue when working on the tests in programs.rs where the out files had a \r after each line causing them to be unequal with the outputs from the interpretter. I asked the agent I was using to fix those files to not have the \r. It decided to use git reset --hard as a solution to the problem *facepalm*. I had not made any git commits. After doing what I could to recover my work, I decided to use the agent to redo the remaining work that I had already done (in a safer mode). I checked its work by rerunning the tests that I had been passing before it reset my work.