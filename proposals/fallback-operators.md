---
title: Coalescing operator ?? for a fallback value or a given error
authors: [somnicattus]
status: draft
issue:
touches: [glossary.terms, intro.experimental, grammar.expr, fn.operator, fn.loop, error.escape, error.not, type.rules, diag.list, dyn.order, fmt.space, fmt.wrap]
requires: [option-error-operators]
related: [ensure, remove-bool-divert]
---

# Coalescing operator `??` for a fallback value or a given error

## Summary

Adds the coalescing operator `??` on values to the experimental feature `option-error-operators` (`[intro.experimental]`). `x ?? d` gives the fallback value `d` when `x` is `None` or `Err(_)`, and `x ?? fail e` fails with the error `e` there instead: the right operand of `??` may start with `fail` without parentheses. Both are shorthands for `match` that evaluate their right operand only when it is used. With postfix `?` and `?T?`, which turn the error of an expression into a value, they also apply to an expression that fails: `expr? ?? d`, `expr?T? ?? d`, and `expr? ?? fail e`. On a `Bool`, `||` already gives a fallback (`flag || d`) and `if` a given error (`if !flag { fail e }`), so `??` does not take a `Bool`.

## Motivation

### 1. Giving a domain error for an absent value

Postfix `!` raises `Option.Missing` on `None`. It has no fields: it says only that a value was absent. Code that reports the failure to its caller usually gives a domain error instead, which takes an `escape` after `!` today:

```emel
user = users.find(id)! escape { Option.Missing -> fail NotFound(id:) }
```

The `escape` names the error that it replaces, which is always the one that the `!` just before it raises. `x ?? fail e` fails with `e` directly, in place of `!` and its `escape`:

```emel
user = users.find(id) ?? fail NotFound(id:)
```

A public boundary is where a domain error is needed most: W3203 warns when the E of a public declaration has `Option.Missing` (`[error.fails]`), because the `?` of a caller cannot tell which `!` raised it. This proposal adds `?? fail e` to the help of W3203.

On a `Bool`, `if` already does this: `if !is_positive(val) { fail OutOfRange(number: val) }` fails with `OutOfRange` when `is_positive(val)` is `False`.

### 2. One error for a group of lookups

Postfix `?` turns the `Option.Missing` of an expression back into `None` (`[error.escape]`), so `?? fail e` also applies to a block of several lookups that fail together:

```emel
order = {
  user = users.find(user_id)!
  item = items.find(item_id)!
  Order(user:, item:)
}? ?? fail NotFound(id: order_id)
```

As with any `?`, every `Option.Missing` that the block raises becomes `None`, not only the one of the last `!`. To give each lookup its own error, apply `?? fail e` to each lookup:

```emel
user = users.find(user_id) ?? fail UserNotFound(id: user_id)
item = items.find(item_id) ?? fail ItemNotFound(id: item_id)
```

### 3. A fallback value that is computed only when needed

`Option.or(opt, default)` (`[api.option]`) and `Result.or(r, default)` (`[api.result]`) are ordinary functions, so `default` is evaluated before the call, even when it is not used. A fallback that calls a function with errors or effects is written with `match` today:

```emel
port = env.get("PORT") match {
  Some(p) -> p
  None    -> read_default_port()
}
```

`env.get("PORT") ?? read_default_port()` evaluates `read_default_port()` only when the variable is not set, and the errors and effects of `read_default_port()` become those of the expression directly, with no function value in between.

### What the current specification already allows

- `Option.or_fail(opt, err)` (`[api.option]`) gives the same result as `opt ?? fail err`, except that `err` is evaluated first. Constructing an error is usually cheap, so for one `Option` value `?? fail` is a notation.
- For an expression that fails, `escape` already replaces an error with another: `expr? ?? fail e` gives the same result as `expr escape { Option.Missing -> fail e }`, and `expr?T? ?? fail e` as an `escape` arm that handles every `T` with `fail e` (`[error.escape]`). A `Result` on the left of `??` usually comes from `?T?` (`[lib.api-rules]`), so `??` on a `Result` is mostly this second form. What `??` adds is a form that sits in the same expressions as postfix `!` and `?`, with no pipe and no block of arms.
- On a `Bool`, `if !flag { fail e }` already fails with `e` when `flag` is `False` (`[fn.if]`). `flag || (fail e)` fails in the same case: `fail e` has type `Never`, which `||` takes as its right operand. The parentheses are needed because `fail` starts an `expr`, not an `and_expr`.
- `Option.or` and `Result.or` give the same result as `??` when the fallback is a value that is already computed. They stay unchanged next to the operator: as ordinary functions they can be passed as function values without writing an anonymous function.

### The reasons `option-error-operators` gives against `expr!(Err)`

`option-error-operators` rejects the form `expr!(Err)` (its Alternatives 2) because `opt!(1)` on `Option[fn(Int) -> Int]` is ambiguous with a call, and because it duplicates `escape`.

- `??` is a binary operator, so `opt ?? fail E` cannot be read as a call of the unwrapped value.
- `x ?? fail e` is a shorthand for one form of `match`, as postfix `!` is: it fails with a given error where `!` fails with a fixed one, and it does not see the error of an `Err(_)` that it replaces. When the new error needs the error it replaces, `escape` is still written, and names the constructor that it replaces.

## Proposal

The operator acts on a value. Together with postfix `!` and `?` of `option-error-operators`, the conversions are named on two axes: the path of control flow where the absence of a value ends, and whether the absence is moved unchanged or replaced with the right operand of `??`:

| | Moved unchanged (postfix) | Replaced with the right operand of `??` |
|---|---|---|
| **Rejoin**: the absence ends on normal completion, as a value | `expr?`: `Option.Missing` to `None`; `expr?T?`: a raised `e` to `Err(e)` | `x ?? d`: `None` and `Err(_)` to `d` |
| **Divert**: the absence ends in `fails` | `x!`: `None` to `Option.Missing`, `Err(e)` to `e` | `x ?? fail e`: `None` and `Err(_)` to `e` |

- `??` is the coalescing operator. Its right operand says where the absence ends: a value rejoins it to normal completion, and `fail e` diverts it into `fails`.
- `Option.Missing` has no fields, so it carries in `fails` what `None` carries as a value: nothing. The postfix operators therefore lose nothing. `??` replaces an absence that carries nothing, except an `Err(_)`, whose error it discards, as `Result.or` does (Alternative 7).
- On a `Bool`, `flag || d` gives `d` on `False`, and `if !flag { fail e }` fails with `e`, so `??` does not take a `Bool` (Alternative 6).

With postfix `?` and `?T?`, which rejoin one error in the `fails` of an expression as a value (`Option.Missing` as `None`, the named `T` as `Err(_)`), `??` writes each of the four combinations of where the absence is and what replaces it:

| Where the absence is | Replaced by a value | Replaced by an error |
|---|---|---|
| A value: `None`, `Err(_)` | `x ?? d` | `x ?? fail e` |
| An error in the `fails` of an expression | `expr? ?? d`, `expr?T? ?? d` | `expr? ?? fail e`, `expr?T? ?? fail e` |

- `Err(_)` in the row "A value" is usually a failure that `?T?` turned into a `Result`: standard library APIs fail rather than return `Result` (`[lib.api-rules]`). So `Int.parse(s)?ParseError? ?? 0` gives `0`, and `Int.parse(s)?ParseError? ?? fail Invalid(input: s)` fails with `Invalid`, in place of a `ParseError`. The name in `?T?` says which error is discarded.
- The cases that a cell leaves out are written otherwise: `||` to give a value and `if` to give an error on `False`, and `escape` for an error that the new error needs to look at.

```emel
user = users.find(id) ?? fail NotFound(id:)
port = env.get("PORT") ?? "8080"
count = Int.parse(s)?ParseError? ?? 0
```

### Composing with postfix `!` and `?`

Postfix `!` diverts an absence into `fails`, and postfix `?` around an expression rejoins it as a value. A sequence of steps that may each be absent therefore needs no operator of its own: a pipe, a method call or field access, and the statements of a block all stop at the first `!` that fails, and the `?` around them gives one `None` for all of them. `??` then gives the value or the error for the whole sequence:

```emel
city = (find_user(id)!.address!.city)? ?? "unknown"
name = (find_user(id)! |> display_name)? ?? "guest"
email = (find_user(id)! |> primary_email)!? ?? fail NoEmail(id:)
```

- In the first line, the field `address` has type `Option[Address]`, and the `?` covers both `!`.
- In the second, `display_name` returns a `String`, so the parenthesized expression with `?` has type `Option[String]`.
- In the third, `primary_email` returns an `Option[String]`: the `!` after the parentheses takes out its contents, and the `?` turns either absence into one `None`. Without the parentheses and the `?`, `find_user(id)! |> primary_email ?? fail NoEmail(id:)` replaces only the absence of the email, and the `Option.Missing` of `find_user(id)!` stays in `fails`.

### Syntax

Add `??` to `pipe_expr` in `[grammar.expr]`, at the rank of `|>`, with a right operand that may start with `fail`:

```ebnf
pipe_expr = or_expr { "|>" or_expr | "??" [ "fail" ] or_expr }
```

- Without `option-error-operators`, `pipe_expr` has only `|>`.
- `??` has the rank of `|>` in `[fn.operator]`, and associates to the left together with it, so a pipeline is read from left to right: `x |> f ?? d |> g` is `((x |> f) ?? d) |> g`.
- A chain of fallbacks is written with parentheses: `a ?? (b ?? c)` and `a ?? (b ?? fail E)` give the contents of the first of `a` and `b` that is present, and evaluate `a`, `b` and the last operand in that order, only as far as needed. Without them, `a ?? b ?? c` is `(a ?? b) ?? c`, and `a ?? b` with `b: Option[A]` is a type mismatch (E3001), whose help suggests the parenthesized form (Alternatives 3 and 8).
- Consequences of the rank: `xs |> List.first ?? 0` is `(xs |> List.first) ?? 0`, and `opt ?? d |> f` is `(opt ?? d) |> f`. An operator of a higher rank stays in its operand: `x ?? 0 > n` is `x ?? (0 > n)`, and `x ?? a || b` is `x ?? (a || b)`. `x ?? d escape { ... }` is `(x ?? d) escape { ... }`.
- `x ?? fail e` is `x ?? (fail e)`. The operand of that `fail` is an `or_expr`, so `x ?? fail e |> f` is `(x ?? fail e) |> f`, and `x ?? fail e ?? d` is `(x ?? fail e) ?? d`, whose fallback `d` applies to the contents of `x`, not to `x`.
- The lexer reads `??` as one token, longest match first: `x??? d` is `x`, `??`, `?`, `d`, a syntax error (E1101), written `x? ?? d`; `x?T??0` is `x`, `?`, `T`, `??`, `0`, written `x?T? ?? 0`; and adjacent postfix `?` or `?T?` (`x?T??U?`, `x?T??`, `x??T?`, `x??`) merge their touching `?` into `??` (`x??T?` parses as `x ?? (T?)`, and the rest are syntax errors), so consecutive postfix `?` or `?T?` are separated by whitespace or parentheses (`x?T? ?U?`, `x?T? ?`, `x? ?T?`, `x? ?`, `(x?)?`).
- Line continuation (`[lex.continuation]`): `??` at the start of a line is a binary operator, so it continues the previous line by rule 1, with or without `fail` after it.
- `emela fmt` places one space before and after `??`, as for the other binary operators, places one space before a postfix `?` or `?T?` that immediately follows another (`x?T? ?U?`, `x?T? ?`, `x? ?T?`, `x? ?`, `[fmt.space]`) so that the adjacent `?` do not become `??`, and breaks `??` in the same places as `|>` (`[fmt.wrap]`).

### Meaning

`x ?? d` is a shorthand for `match`, where `v` is a fresh name that is not visible in `d`:

```emel
# x ?? d, x: Option[A]
x match {
  Some(v) -> v
  None    -> d
}

# x ?? fail e, x: Option[A]
x match {
  Some(v) -> v
  None    -> fail e
}
```

On `Result[A, F]`, `Ok(v)` produces `v`, and `Err(_)` produces `d` or fails with `e`, which discards the error of `Err`, as `Result.or` does (Alternative 7).

`x ?? d` always takes out the contents of `x`, whatever the type of `d`, so it is never an `Option` that falls back to `d`: `d` of type `Option[A]` for `x: Option[A]` is a type mismatch (E3001) unless `A` is `Never`. An `Option` that falls back to `b` is written `(a ?? b!)?`: `b!` raises `Option.Missing` when `b` is `None`, and `?` turns it back into `None` (Alternative 8).

- `x` is evaluated first, and `d` or `e` only when `x` is `None` or `Err(_)` (`[dyn.order]`).
- `??` does not apply to `Bool` (E3208): `flag || d` already gives `d` on `False`, and `if !flag { ... }` runs its block on `False`, for a given error (`if !flag { fail e }`) or for the errors and effects of a fallback (Alternative 6).
- The operand of `fail` in `x ?? fail e` is an error value, as for any `fail` (`[error.fail]`): a value that is not of an error type is E3202.
- When `x` has type `Never`, the whole has type `Never`, and `d` or `e` is never evaluated.
- The left operand is a value, not an expression that fails: when it is neither `Option`, `Result` nor `Never`, it is E3208. When the left operand has a concrete error in its error set, the help suggests `?` first (`expr? ?? d`) for `Option.Missing`, or `?T?` naming an error (`expr?T? ?? d`).
- `d` of an `x ?? d` in tail position is also a tail position (`[fn.loop]`), as a branch of a match is. `x`, the scrutinee, is not, and neither is `e`, the operand of a `fail`: a call to the name of a loop expression there is E3111.

### Typing rules

1. **`x ?? d`**:
   - If `x : Option[A] fails Ex uses Rx` or `x : Result[A, F] fails Ex uses Rx`, then `x ?? d` has the type of the match it stands for: for `d : D fails Ed uses Rd`, `x ?? d : T fails Ex | Ed uses Rx | Rd`, where `T` is the common type of `A` and `D` (`Never` disappears in the join), and an expected type of the whole is passed to `d`, as to the arms of a match (`[type.rules]`). `F` is not added. When `A` and `D` have no common type, it is a type mismatch (E3001), as between the arms of a match.
   - So `opt ?? 42` with `opt: Option[Never]` has type `Int`, and `None ?? 0` where `Int64` is expected has type `Int64`.
   - If `x : Never fails Ex uses Rx`, then `d` is checked with no expected type, and `x ?? d : Never fails Ex | Ed uses Rx | Rd`.
   - Any other type of `x` is E3208. If the type of `x` is still an undetermined type variable after inference of the enclosing definition finishes, it is also E3208.
2. **`x ?? fail e`**:
   - It is `x ?? (fail e)`, typed by rule 1. `fail e` has type `Never` and adds the single error type `G` of `e` to its errors (`[error.fail]`), so for `x : Option[A]` or `x : Result[A, F]`, `x ?? fail e : A fails Ex | G | Ee uses Rx | Re`.

## Diagnostics

- [ ] `E3208`: the left operand of `??` is not `Option`, `Result`, or `Never`. When the left operand has a concrete error in its error set (`[error.escape]`), the help suggests `?` first (`expr? ?? d`) for `Option.Missing`, or `?T?` naming an error (`expr?T? ?? d`)
- [ ] `E3001` (existing): when the right operand of `??` has type `Option[A]` for a left operand of type `Option[A]`, or `Result[A, G]` for `Result[A, F]`, the help suggests a chain of fallbacks, `a ?? (b ?? c)`, when that `??` is the left operand of another `??` (`a ?? b ?? c`), and otherwise an `Option` that falls back to `b`, `(a ?? b!)?`, or a `Result` that falls back to `b`, `(a ?? b!)?G?` with the name of `G`. The latter is given only when `?T?` can name `G`: a type parameter cannot be named there (E2106)
- [ ] `E3111` (existing): a call to the name of a loop expression in the left operand of `??`, with a label that names the operator
- [ ] `W3203` (`option-error-operators`): the help suggests giving a named error in place of `!` with `opt ?? fail e`, besides `escape`

## Compatibility

- Without `option-error-operators`, `??` is not used in expressions, so no stable program changes meaning.
- The operator belongs to the experimental feature `option-error-operators`, and this proposal requires that one. Under `option-error-operators` today, consecutive postfix `?` or `?T?` without whitespace (`x?T??U?`, `x?T??`, `x??T?`, `x??`) lex as adjacent `?` tokens, and `emela fmt` currently removes whitespace between them. Once `??` is a single token, those adjacent `?` merge into `??` (`x??T?` parses as `x ?? (T?)`, and the rest become syntax errors); consecutive postfix `?` or `?T?` are separated by whitespace or parentheses (`x?T? ?U?`, `x?T? ?`, `x? ?T?`, `x? ?`, `(x?)?`), and `emela fmt` places one space between them (`[fmt.space]`). Because `option-error-operators` is experimental, this change is outside the compatibility guarantees (`[intro.experimental]`).
- `Option.or`, `Option.or_fail` and `Result.or` stay unchanged: as ordinary functions they can be passed as function values without writing an anonymous function.
- `[error.not]` keeps "there is no mapError": `x ?? fail e` does not see the error it replaces.
- Open proposals:
  - `predicate-function-names` (emela-lang/emela#619) reads `foo?` as one name, and lists `foo??bar` as a conflict with a `??` operator. If both land, `foo??bar` needs a rule.
  - `option-type-suffix` (emela-lang/emela#989) reports `Int??` in a type as E1114. With `??` as a token, that check sees one `??` token after the type rather than two `?`, so its rule names the `??` token too.

## Implementation

- Lexer: token `??`. Parser: `??` in `pipe_expr`, with an optional `fail` at the start of its right operand.
- Type checker: the rules above, with E3208 and its help and the help of E3001; the left operand of `??` is not a tail position for E3111; the help of W3203 names `?? fail e`.
- Lowering: expand `??` into `match`, with `fail` in the arm of `?? fail e`. No target needs a change at run time.
- Formatter: place one space before and after `??` (as for other binary operators), place one space before a postfix `?` or `?T?` whose operand ends in postfix `?` or `?T?` (`[fmt.space]`), and break `??` in the same places as `|>` (`[fmt.wrap]`).

## Alternatives

1. **A separate binary divert operator `!!` (`x !! e`), or four operators (`??`, `!!`, `?!`, `!?`)**:
   - `x !! e` would fail with `e` in place of `None` or `Err(_)`, pairing with postfix `!` as `??` pairs with postfix `?`. Rejected for its lexical costs: `!!` at the start of a line is two unary `!` and starts a new statement, so a given error could not end a broken pipeline; `opt!!` would read as `opt` followed by `!!`, so postfix `!` twice would need `(opt!)!`; `!!x` would be two unary `!` in operand position and the binary operator after an operand; and `x!!! e` would read as `x !! (!e)`. `?? fail e` needs only an optional `fail` in the grammar, and `??` at the start of a line continues the previous one.
   - Adding `?!` and `!?` for failing expressions (`expr ?! e`, `expr !? d`) would duplicate `expr? ?? fail e` and `expr? ?? d`, and would read the postfix chains of `option-error-operators` (`x!?`, `x?!`) as binary operators.
2. **`??` on an expression that fails (`expr ?? d` in place of the error that `?` converts)**:
   - Rejected because the usual left operand of a fallback is an `Option` value (`List.find`, `Map.get`, `Env.get`), which `??` on a value takes without postfix `!`. A failing expression is written `expr? ?? d` or `expr?T? ?? d`.
3. **Other ranks**:
   - Below `|>` and right associative: `opt ?? d |> f` would be `opt ?? (d |> f)`, which applies `f` only to the fallback and compiles whenever the types agree.
   - Above `|>` — either between `||` and `|>` (right associative), or at the rank of `||` (Rank 7, left associative together with `||`): a fallback could not end a pipeline without parentheses (`xs |> List.first ?? 0` would be `xs |> (List.first ?? 0)`, E3208, and `x |> f ?? d |> g` would be `x |> (f ?? d) |> g`).
   - Right associative, so that a chain of fallbacks needs no parentheses (`a ?? b ?? c` would be `a ?? (b ?? c)`): right associativity needs a rank of its own, since at the rank of `|>` it would leave `x |> f ?? d |> g` without a reading, and the ranks below and above `|>` are rejected above. At any rank, `??` would also be the first right associative operator: the binary operators of `[fn.operator]` are all left associative, except the comparisons, which are non-associative.
4. **Functions only (`Option.or`, `Option.or_fail`, `Option.or_else`)**:
   - `Option.or` and `Option.or_fail` evaluate the fallback before the call and need a pipe or nested calls inside `!` and `?` chains.
   - A lazy `Option.or_else(opt, || compute())` requires a lambda at every call site, and passes the errors and effects of the fallback through the hidden set variables of the parameter's function type (`[error.fails]`). The operator needs neither.
5. **Other spellings for `??` (`or`, `||`, `else`)**:
   - **`or` (`x or d`, `x or fail e`)**: removes all lexical clashes with `?` (`x? ?? d`, `x?T? ?? 0`, `x?T? ?U?`, `x? ?T?`, emela-lang/emela#619, emela-lang/emela#989). Rejected because a reserved word `or` breaks identifiers including `Option.or` and `Result.or`, and as a contextual keyword (`[kw.contextual]`) a line starting with `or` is ambiguous between continuing the previous line and a statement starting with a variable `or` (`or -1`, `or (d)`). On a `Bool`, `a or b` would also either error or duplicate `a || b`. It remains the candidate if the lexical clashes of `??` become a problem.
   - **`||` extended to `Option` and `Result` (`x || d`, `x || fail e`)**: needs no new token, and `||` on a non-`Bool` is E3001 today. Rejected because `||` at the start of a line starts an anonymous function (`[lex.continuation]`) and cannot continue a broken pipeline, its Rank 7 precedence needs parentheses after `|>`, and left associativity lets `ob || f1 || f2` on `ob: Option[Bool]` fall through `Some(False)` to `f2`.
   - **`else` (`x else d`, `x else fail e`)**: already a reserved word (`[kw.reserved]`) that continues the previous line (`[lex.continuation]`). Rejected because `else` already follows `if` (`[grammar.expr]`): `if c { opt } else d` attaches `else` to `if` as a syntax error, and it clashes with `else` of an inner `if`, which the ensure statement avoids by writing `instead` (`[fn.ensure]`).
6. **`??` on `Bool`**:
   - Rejected because `||` already is the fallback of a `Bool`. Taking `True` as `Some(())` and `False` as `None`, `??` would take out the contents, as it does on an `Option`, so `d` would have to be `()`, and `flag ?? d` would be `if !flag { d }`. A fallback `Bool` is `flag || d`, which evaluates `d` only when needed (`[fn.operator]`), and a given error is `if !flag { fail e }` (or `ensure flag instead { fail e }`, `[fn.ensure]`).
7. **`??` on `Option` only (`r.ok() ?? d` for a `Result`)**:
   - A `Result` would be converted with `Result.ok` (`[api.result]`) before `??`, so that discarding the error of `Err(_)` is written at the use site.
   - Rejected because standard library APIs fail rather than return `Result` (`[lib.api-rules]`), so the usual `Result` on the left of `??` comes from `?T?`, which already names the error that is discarded: `.ok()` would be added to each of those fallbacks (`Int.parse(s)?ParseError?.ok() ?? 0`) without naming anything more. In the first table of Proposal, `x!` would also take a `Result` where `x ?? fail e` would not.
8. **A typing rule that keeps the value of `x` when `d` has type `Option[A]` (`a ?? b ?? c` without parentheses)**:
   - When `d` has type `Option[A]` for `x: Option[A]`, or `Result[A, G]` for `x: Result[A, F]`, `x ?? d` would have the type of `d`, and `Some(v)` and `Ok(v)` would produce themselves. `a ?? b ?? c`, read `(a ?? b) ?? c`, would then give the contents of the first of `a` and `b` that is present, or `c`, and `a ?? b` would be an `Option` that falls back to `b`.
   - Rejected because whether `??` takes out the contents would depend on the type of its right operand, and the two rules would overlap while the type of `d` has undetermined type variables: `x ?? None` with `x: Option[Option[Int]]` could take out the contents, with type `Option[Int]`, or keep the value of `x`, with type `Option[Option[Int]]`, so a priority between the rules would be needed. Without the rule, a chain of fallbacks is `a ?? (b ?? c)`, and an `Option` that falls back to `b` is `(a ?? b!)?`, which the help of E3001 suggests.

## Prior art

- **Null coalescing** (C# and Swift `??`, Kotlin `?:`): gives a fallback for an absent value and evaluates it only when needed. Here `??` also applies to `Result`, and does not apply to a `Bool`.
- **Raising a given error on absence** (Kotlin `?: throw e`, Swift `guard let ... else { throw e }`): the same effect as `x ?? fail e`, written with the fallback operator and a throw expression. Here the error is checked in `fails`.
- **Catching an error and raising another** (a catch clause that throws a new exception): the general form, which `escape` provides. `expr? ?? fail e` and `expr?T? ?? fail e` restrict it to the one error that `?` converts, without access to the error it replaces.

## Open questions

- **`??` versus the keyword `or` (`x or d`, `x or fail e`; Alternative 5)**: Making `??` a single token conflicts lexically with adjacent `?` tokens of `option-error-operators`: `x? ?? d` and `x?T? ?? 0` require a space, and consecutive postfix `?` or `?T?` without whitespace (`x?T??U?`, `x?T??`, `x??T?`, `x??` — currently valid under `option-error-operators` and emitted by `emela fmt`, with `x??T?` changing meaning to `x ?? (T?)`) require whitespace or parentheses and an exception in `[fmt.space]`, in addition to the interactions with emela-lang/emela#619 and emela-lang/emela#989. Using `or` avoids all lexical clashes and adds no new punctuation, at the cost of overlapping conceptually with `||` (especially on `Bool`), clashing with `Option.or` / `Result.or` as a reserved word, or needing line-continuation rules as a contextual keyword (`or -1`, `or (d)`). Should this proposal keep `??` or switch to `or`?

## Decision
