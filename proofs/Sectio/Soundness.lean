import Std.Data.ExtTreeSet

/-!
# Soundness, without rule names

Terms are given two meanings: a relation (`Spec`) and a parser (`run`).
The theorem says that every success of the parser is allowed by the relation.

Rule names, and hence recursion and divergence, are not covered yet.
Without them every parser terminates, so `run` is an ordinary total function.
-/

namespace Sectio

/-! ## Syntax -/

abbrev Label := String

/-- Terms over tokens `T`. The index is the type of the result. -/
inductive Term (T : Type) : Type → Type 1 where
  | pure {A : Type} (a : A) : Term T A
  | empty {A : Type} : Term T A
  | abort {A : Type} : Term T A
  | expected {A : Type} (l : Label) : Term T A
  | item : Term T T
  | bind {A B : Type} (p : Term T A) (k : A → Term T B) : Term T B
  | orElse {A : Type} (p q : Term T A) : Term T A
  | quiet {A : Type} (p : Term T A) : Term T A
  | label {A : Type} (l : Label) (p : Term T A) : Term T A

/-! ## Parsing as a relation -/

/-- `Spec t w i a j`: starting at `i`, `t` may produce `a` and stop at `j`. -/
def Spec {T A : Type} (t : Term T A) (w : Array T) (i : Nat) (a : A) (j : Nat) : Prop :=
  match t with
  | .pure b => a = b ∧ j = i ∧ i ≤ w.size
  | .empty => False
  | .abort => False
  | .expected _ => False
  | .item => w[i]? = some a ∧ j = i + 1
  | .bind p k => ∃ b m, Spec p w i b m ∧ Spec (k b) w m a j
  | .orElse p q => Spec p w i a j ∨ Spec q w i a j
  | .quiet p => Spec p w i a j
  | .label _ p => Spec p w i a j

/-! ## Computation: the parser -/

/-- Equality of these sets is equality of their elements. -/
abbrev Labels := Std.ExtTreeSet Label

/-- `none` is the empty log. `some (k, X)`: at position `k`, one of `X` was expected. -/
abbrev Log := Option (Nat × Labels)

/-- Keeps the farther log, and merges the labels when the positions are equal. -/
def Log.join : Log → Log → Log
  | none, y => y
  | x, none => x
  | some (k, x), some (l, y) =>
    if k > l then some (k, x)
    else if k < l then some (l, y)
    else some (k, x ∪ y)

inductive Outcome (A : Type) where
  | success (a : A) (next : Nat)
  | recoverable
  | committed

def run {T A : Type} (t : Term T A) (w : Array T) (i : Nat) : Log × Outcome A :=
  match t with
  | .pure a => (none, .success a i)
  | .empty => (none, .recoverable)
  | .abort => (none, .committed)
  | .expected l => (some (i, {l}), .recoverable)
  | .item =>
    match w[i]? with
    | some a => (none, .success a (i + 1))
    | none => (none, .recoverable)
  | .bind p k =>
    match run p w i with
    | (log, .success a j) =>
      let (log', r) := run (k a) w j
      (log.join log', r)
    | (log, .recoverable) => (log, .recoverable)
    | (log, .committed) => (log, .committed)
  | .orElse p q =>
    match run p w i with
    | (log, .recoverable) =>
      let (log', r) := run q w i
      (log.join log', r)
    | other => other
  | .quiet p => (none, (run p w i).2)
  | .label l p =>
    match run p w i with
    | (some (k, x), r) => (some (k, if k = i then {l} else x), r)
    | (none, r) => (none, r)

/-! ## Theorems -/

/-- The relation only relates positions inside the input, and never goes backwards. -/
theorem Spec.bounds {T A : Type} {t : Term T A} {w : Array T} {i j : Nat} {a : A}
    (h : Spec t w i a j) : i ≤ j ∧ j ≤ w.size := by
  induction t generalizing i j with
  | pure b => obtain ⟨_, rfl, hi⟩ := h; exact ⟨Nat.le_refl _, hi⟩
  | empty => exact h.elim
  | abort => exact h.elim
  | expected l => exact h.elim
  | item =>
    obtain ⟨hw, rfl⟩ := h
    obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp hw
    exact ⟨Nat.le_succ i, hi⟩
  | bind p k ihp ihk =>
    obtain ⟨b, m, hp, hk⟩ := h
    exact ⟨Nat.le_trans (ihp hp).1 (ihk b hk).1, (ihk b hk).2⟩
  | orElse p q ihp ihq => exact h.elim ihp ihq
  | quiet p ih => exact ih h
  | label l p ih => exact ih h

/-- **Soundness.** Every success of the parser is allowed by `Spec`.
The start position must be inside the input, which is the precondition of parsers. -/
theorem soundness {T A : Type} (t : Term T A) {w : Array T} {i j : Nat} {a : A}
    (hi : i ≤ w.size) (h : (run t w i).2 = .success a j) : Spec t w i a j := by
  induction t generalizing i j with
  | pure b =>
    simp only [run, Outcome.success.injEq] at h
    exact ⟨h.1.symm, h.2.symm, hi⟩
  | empty => simp [run] at h
  | abort => simp [run] at h
  | expected l => simp [run] at h
  | item =>
    simp only [run] at h
    split at h
    · next b hb =>
      simp only [Outcome.success.injEq] at h
      exact ⟨h.1 ▸ hb, h.2.symm⟩
    · simp at h
  | bind p k ihp ihk =>
    simp only [run] at h
    split at h
    · next log b m hp =>
      -- `p` succeeded and stopped at `m`, which is inside the input because `Spec p` says so.
      have sp : Spec p w i b m := ihp hi (by rw [hp])
      exact ⟨b, m, sp, ihk b sp.bounds.2 h⟩
    · simp at h
    · simp at h
  | orElse p q ihp ihq =>
    simp only [run] at h
    split at h
    · exact .inr (ihq hi h)
    · exact .inl (ihp hi h)
  | quiet p ih => exact ih hi h
  | label l p ih =>
    simp only [run] at h
    split at h <;> next hp => exact ih hi (by rw [hp]; exact h)

/-- The parser never leaves the input, and never goes backwards. -/
theorem run_bounds {T A : Type} (t : Term T A) {w : Array T} {i j : Nat} {a : A}
    (hi : i ≤ w.size) (h : (run t w i).2 = .success a j) : i ≤ j ∧ j ≤ w.size :=
  (soundness t hi h).bounds

/-- The converse of soundness fails: `1` is allowed by `Spec`, but never returned. -/
theorem not_complete :
    ∃ (t : Term Char Nat) (w : Array Char) (a j : Nat),
      Spec t w 0 a j ∧ (run t w 0).2 ≠ .success a j :=
  ⟨.orElse (.pure 0) (.pure 1), #[], 1, 0, .inr ⟨rfl, rfl, Nat.le_refl _⟩, by simp [run]⟩

/-! ## Derived terms

Soundness needs no extra proof for these, because they are ordinary terms.
`many` and `some` need rule names. -/

namespace Term

variable {T A : Type}

def must (p : Term T A) : Term T A := .orElse p .abort

def satisfy (l : Label) (f : T → Bool) : Term T T :=
  .orElse (.bind .item fun t => if f t then .pure t else .empty) (.expected l)

def optional (p : Term T A) : Term T (Option A) :=
  .orElse (.bind p fun a => .pure (some a)) (.pure none)

def not (p : Term T A) : Term T Unit :=
  .quiet (.bind (optional p) fun
    | none => .pure ()
    | some _ => .empty)

def eof : Term T Unit := .orElse (not .item) (.expected "end of input")

def «opaque» (l : Label) (p : Term T A) : Term T A := .orElse (.expected l) (.quiet p)

end Term

/-! ## Examples -/

section Examples

/-- Makes a result comparable and printable. -/
private def view {A : Type} : Log × Outcome A → Option (Nat × List Label) × String × Option (A × Nat)
  | (log, r) =>
    (log.map fun (k, x) => (k, x.toList),
      match r with
      | .success a j => ("success", some (a, j))
      | .recoverable => ("recoverable", none)
      | .committed => ("committed", none))

private def digit : Term Char Char := .satisfy "digit" Char.isDigit
private def minus : Term Char Char := .satisfy "-" (· == '-')

-- `digit` on "7x"
#guard view (run digit #['7', 'x'] 0) == (none, "success", some ('7', 1))
#guard view (run digit #['7', 'x'] 1) == (some (1, ["digit"]), "recoverable", none)

-- An optional "-" and a digit, on "x". The label of the skipped "-" is kept.
#guard view (run (.bind (.optional minus) fun _ => digit) #['x'] 0)
  == (some (0, ["-", "digit"]), "recoverable", none)

-- `label` renames only the start position, while `opaque` hides everything.
private def twoDigits : Term Char Char := .bind digit fun _ => digit
#guard view (run (.label "number" twoDigits) #['x'] 0) == (some (0, ["number"]), "recoverable", none)
#guard view (run (.label "number" twoDigits) #['7', 'x'] 0) == (some (1, ["digit"]), "recoverable", none)
#guard view (run (.«opaque» "number" twoDigits) #['7', 'x'] 0) == (some (0, ["number"]), "recoverable", none)

-- The farther log is kept, whichever branch it comes from.
#guard view (run (.orElse twoDigits minus) #['7', 'x'] 0) == (some (1, ["digit"]), "recoverable", none)
#guard view (run (.orElse minus twoDigits) #['7', 'x'] 0) == (some (1, ["digit"]), "recoverable", none)

-- A committed failure inside `not` goes through.
#guard view (run (.not (.must digit)) #['x'] 0) == (none, "committed", none)

end Examples

end Sectio
