import Sectio.Separated

/-!
# Example: termination of nested rules

A small version of JSON, where values contain lists of values. The theorems about `sepBy` in
`Sectio.Separated` cannot start here: they assume that the repeated parser returns, but that parser
is `value` itself. `Grammar.NoLeftRecursion.returns` covers all rules at once.

The grammar uses `>>=` in an essential way: `value` reads one character, and that character
decides what is read next. So `Sectio.LL1` does not apply.
-/

namespace Sectio

open Term

private inductive Json where
  | digit (c : Char)
  | string (cs : List Char)
  | array (items : List Json)
  | object (members : List (List Char × Json))

private inductive Rule : Type → Type
  | value : Rule Json
  | spaces : Rule (List Char)
  | string : Rule (List Char)
  | items : Rule (List Json)
  | members : Rule (List (List Char × Json))

/-- One character, after any number of spaces. -/
private def symbol (c : Char) : Term Char Rule Char :=
  keepRight (.rule .spaces) (.satisfy c.toString (· == c))

private def member : Term Char Rule (List Char × Json) :=
  .bind (symbol '"') fun _ => .bind (.rule .string) fun key =>
    .bind (symbol ':') fun _ => .bind (must (.rule .value)) fun value => .pure (key, value)

private def json : Grammar Char Rule
  | _, .value =>
    .bind (.rule .spaces) fun _ => .bind .item fun c =>
      if c = '[' then
        .bind (sepBy (.rule .value) (.rule .items)) fun xs =>
          .bind (must (symbol ']')) fun _ => .pure (.array xs)
      else if c = '{' then
        .bind (sepBy member (.rule .members)) fun xs =>
          .bind (must (symbol '}')) fun _ => .pure (.object xs)
      else if c = '"' then .bind (.rule .string) fun cs => .pure (.string cs)
      else if c.isDigit then .pure (.digit c)
      else .empty
  | _, .spaces => .manyBody (.satisfy "space" (· == ' ')) (.rule .spaces)
  -- The rest of a string, up to the closing quote.
  | _, .string => .manyTillBody .item (.satisfy "\"" (· == '"')) (.rule .string)
  | _, .items => .manyBody (keepRight (symbol ',') (must (.rule .value))) (.rule .items)
  | _, .members => .manyBody (keepRight (symbol ',') (must member)) (.rule .members)

/-- What the rules may return without consuming input: repetitions may be empty, but a value and
the rest of a string are not. -/
private def nullable : ∀ {A}, Rule A → A → Prop
  | _, .value, _ | _, .string, _ => False
  | _, .spaces, _ | _, .items, _ | _, .members, _ => True

private theorem json_coversNullable : json.CoversNullable nullable := by
  intro A r a h
  cases r <;>
    simp_all [json, nullable, manyTillBody, someOf, satisfy, Nullable]

/-- Without consuming input, rules only call `spaces`, which only calls itself after a space. -/
private theorem json_noLeftRecursion : json.NoLeftRecursion nullable := by
  refine .of_rank (fun | .spaces => 0 | _ => 1) fun r r' h => ?_
  cases r <;>
    simp [json, nullable, manyBody, manyTillBody, someOf, keepRight, map2, symbol, satisfy,
      LeftCalls, Nullable] at h <;>
    (subst h; exact Nat.zero_lt_one)

/-- **Every rule of the grammar returns, on every input**, although values contain values. -/
theorem json_returns {A : Type} (r : Rule A) (w : Array Char) {i : Nat} (hi : i ≤ w.size) :
    ∃ x, Returns json (.rule r) w i x :=
  json_noLeftRecursion.returns json_coversNullable (.rule r) w hi

private def readsAll (s : String) : Bool :=
  match run json 40 (.rule .value) s.toList.toArray 0 with
  | some (_, .success _ j) => j == s.length
  | _ => false

#guard readsAll "{\"a\": [1, {}, [ ]], \"b\": \"[\"}"
#guard !readsAll "[1, ]"
#guard !readsAll "{\"a\" 1}"

end Sectio
