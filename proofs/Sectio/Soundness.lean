import Std.Data.ExtTreeSet

/-!
# Soundness

Terms are given two meanings: a relation (`Spec`) and a parser (`run`).
The theorem says that every success of the parser is allowed by the relation.

A grammar assigns a term to every rule name, and the terms may mention rule names again.
Both meanings of a rule name are least fixed points, built by unfolding the grammar `n` times.
A parser that has not returned after `n` unfoldings gives `none`, and one that never does diverges.

`many` is covered as the recursive definition (`Term.manyBody`).
That the loop in the F# implementation is equivalent to it is not proved here.
If the repeated term succeeds without consuming input, the repetition diverges here,
while the F# implementation raises `EmptyRepetition` as a safeguard.
-/

namespace Sectio

/-! ## Syntax -/

abbrev Label := String

/-- Terms over tokens `T` and rule names `N`. The index is the type of the result.
`N A` is the type of the names of the rules whose result type is `A`. -/
inductive Term (T : Type) (N : Type → Type) : Type → Type 1 where
  | pure {A : Type} (a : A) : Term T N A
  | empty {A : Type} : Term T N A
  | abort {A : Type} : Term T N A
  | expected {A : Type} (l : Label) : Term T N A
  | item : Term T N T
  | position : Term T N Nat
  | bind {A B : Type} (p : Term T N A) (k : A → Term T N B) : Term T N B
  | orElse {A : Type} (p q : Term T N A) : Term T N A
  | quiet {A : Type} (p : Term T N A) : Term T N A
  | label {A : Type} (l : Label) (p : Term T N A) : Term T N A
  | rule {A : Type} (r : N A) : Term T N A

/-- A grammar assigns a term of the same result type to every rule name. -/
abbrev Grammar (T : Type) (N : Type → Type) := ∀ A, N A → Term T N A

variable {T : Type} {N : Type → Type} {A : Type}

/-! ## Parsing as a relation -/

/-- `R w i a j`: starting at `i`, the result may be `a`, stopping at `j`. -/
abbrev Rel (T A : Type) := Array T → Nat → A → Nat → Prop

/-- The relation of a term, given the relations `σ` of the rule names. -/
def specWith (σ : ∀ A, N A → Rel T A) {A : Type} (t : Term T N A) : Rel T A :=
  fun w i a j =>
    match t with
    | .pure b => a = b ∧ j = i ∧ i ≤ w.size
    | .empty => False
    | .abort => False
    | .expected _ => False
    | .item => w[i]? = some a ∧ j = i + 1
    | .position => a = i ∧ j = i ∧ i ≤ w.size
    | .bind p k => ∃ b m, specWith σ p w i b m ∧ specWith σ (k b) w m a j
    | .orElse p q => specWith σ p w i a j ∨ specWith σ q w i a j
    | .quiet p => specWith σ p w i a j
    | .label _ p => specWith σ p w i a j
    | .rule r => σ _ r w i a j

/-- The relations of the rule names after `n` unfoldings, starting from the empty relation. -/
def specRules (g : Grammar T N) : Nat → ∀ A, N A → Rel T A
  | 0 => fun _ _ _ _ _ _ => False
  | n + 1 => fun _ r => specWith (specRules g n) (g _ r)

/-- `Spec g t w i a j`: after some number of unfoldings,
`t` may start at `i`, produce `a` and stop at `j`. -/
def Spec (g : Grammar T N) (t : Term T N A) : Rel T A :=
  fun w i a j => ∃ n, specWith (specRules g n) t w i a j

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

/-- `none` means that the parser has not returned. -/
abbrev Parser (T A : Type) := Array T → Nat → Option (Log × Outcome A)

/-- The parser of a term, given the parsers `ρ` of the rule names. -/
def runWith (ρ : ∀ A, N A → Parser T A) {A : Type} (t : Term T N A) : Parser T A :=
  fun w i =>
    match t with
    | .pure a => some (none, .success a i)
    | .empty => some (none, .recoverable)
    | .abort => some (none, .committed)
    | .expected l => some (some (i, {l}), .recoverable)
    | .item =>
      match w[i]? with
      | some a => some (none, .success a (i + 1))
      | none => some (none, .recoverable)
    | .position => some (none, .success i i)
    | .bind p k =>
      match runWith ρ p w i with
      | none => none
      | some (log, .success a j) =>
        (runWith ρ (k a) w j).map fun (log', r) => (log.join log', r)
      | some (log, .recoverable) => some (log, .recoverable)
      | some (log, .committed) => some (log, .committed)
    | .orElse p q =>
      match runWith ρ p w i with
      | some (log, .recoverable) =>
        (runWith ρ q w i).map fun (log', r) => (log.join log', r)
      | other => other
    | .quiet p => (runWith ρ p w i).map fun (_, r) => (none, r)
    | .label l p =>
      (runWith ρ p w i).map fun
        | (some (k, x), r) => (some (k, if k = i then {l} else x), r)
        | (none, r) => (none, r)
    | .rule r => ρ _ r w i

/-- The parsers of the rule names after `n` unfoldings, starting from the one that never returns. -/
def runRules (g : Grammar T N) : Nat → ∀ A, N A → Parser T A
  | 0 => fun _ _ _ _ => none
  | n + 1 => fun _ r => runWith (runRules g n) (g _ r)

/-- Runs `t` with at most `n` nested unfoldings of the rules. -/
def run (g : Grammar T N) (n : Nat) (t : Term T N A) : Parser T A :=
  runWith (runRules g n) t

/-- `t` returns `x` after some number of unfoldings. If there is no such `x`, `t` diverges. -/
def Returns (g : Grammar T N) (t : Term T N A) (w : Array T) (i : Nat)
    (x : Log × Outcome A) : Prop :=
  ∃ n, run g n t w i = some x

/-! ## The relation is the least fixed point -/

theorem specWith_mono {σ τ : ∀ A, N A → Rel T A}
    (hστ : ∀ A (r : N A) w i a j, σ A r w i a j → τ A r w i a j)
    {t : Term T N A} {w : Array T} {i j : Nat} {a : A}
    (h : specWith σ t w i a j) : specWith τ t w i a j := by
  induction t generalizing i j with
  | pure b => exact h
  | empty => exact h
  | abort => exact h
  | expected l => exact h
  | item => exact h
  | position => exact h
  | bind p k ihp ihk =>
    obtain ⟨b, m, hp, hk⟩ := h
    exact ⟨b, m, ihp hp, ihk b hk⟩
  | orElse p q ihp ihq => exact h.imp ihp ihq
  | quiet p ih => exact ih h
  | label l p ih => exact ih h
  | rule r => exact hστ _ r _ _ _ _ h

theorem specRules_succ (g : Grammar T N) (n : Nat) :
    ∀ A (r : N A) w i a j, specRules g n A r w i a j → specRules g (n + 1) A r w i a j := by
  induction n with
  | zero => intro _ _ _ _ _ _ h; exact h.elim
  | succ n ih => intro _ _ _ _ _ _ h; exact specWith_mono ih h

/-- More unfoldings only add results. -/
theorem specRules_le (g : Grammar T N) {n m : Nat} (hnm : n ≤ m) :
    ∀ A (r : N A) w i a j, specRules g n A r w i a j → specRules g m A r w i a j := by
  induction hnm with
  | refl => intro _ _ _ _ _ _ h; exact h
  | step _ ih => intro _ _ _ _ _ _ h; exact specRules_succ g _ _ _ _ _ _ _ (ih _ _ _ _ _ _ h)

/-- `Spec g` interprets every form of terms as `specWith` does. -/
theorem Spec.eq_specWith (g : Grammar T N) (t : Term T N A)
    (w : Array T) (i : Nat) (a : A) (j : Nat) :
    Spec g t w i a j ↔ specWith (fun _ r => Spec g (.rule r)) t w i a j := by
  constructor
  · rintro ⟨n, h⟩
    exact specWith_mono (fun _ _ _ _ _ _ h => ⟨n, h⟩) h
  · intro h
    induction t generalizing i j with
    | pure b => exact ⟨0, h⟩
    | empty => exact h.elim
    | abort => exact h.elim
    | expected l => exact h.elim
    | item => exact ⟨0, h⟩
    | position => exact ⟨0, h⟩
    | bind p k ihp ihk =>
      obtain ⟨b, m, hp, hk⟩ := h
      obtain ⟨n₁, hp⟩ := ihp _ _ _ hp
      obtain ⟨n₂, hk⟩ := ihk b _ _ _ hk
      exact ⟨max n₁ n₂, b, m, specWith_mono (specRules_le g (Nat.le_max_left ..)) hp,
        specWith_mono (specRules_le g (Nat.le_max_right ..)) hk⟩
    | orElse p q ihp ihq =>
      rcases h with h | h
      · obtain ⟨n, h⟩ := ihp _ _ _ h; exact ⟨n, .inl h⟩
      · obtain ⟨n, h⟩ := ihq _ _ _ h; exact ⟨n, .inr h⟩
    | quiet p ih => exact ih _ _ _ h
    | label l p ih => exact ih _ _ _ h
    | rule r => exact h

/-- **Fixed point.** A rule name means the same as the term that the grammar assigns to it. -/
theorem Spec.rule_iff (g : Grammar T N) (r : N A) (w : Array T) (i : Nat) (a : A) (j : Nat) :
    Spec g (.rule r) w i a j ↔ Spec g (g A r) w i a j := by
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero => exact h.elim
    | succ n => exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨n + 1, h⟩

/-- **Leastness.** `Spec g` is contained in every interpretation closed under the grammar. -/
theorem Spec.least {g : Grammar T N} {σ : ∀ A, N A → Rel T A}
    (hσ : ∀ A (r : N A) w i a j, specWith σ (g A r) w i a j → σ A r w i a j)
    {t : Term T N A} {w : Array T} {i j : Nat} {a : A}
    (h : Spec g t w i a j) : specWith σ t w i a j := by
  obtain ⟨n, h⟩ := h
  refine specWith_mono ?_ h
  clear h
  induction n with
  | zero => intro _ _ _ _ _ _ h; exact h.elim
  | succ n ih => intro _ _ _ _ _ _ h; exact hσ _ _ _ _ _ _ (specWith_mono ih h)

/-! ## The parser is the least fixed point -/

theorem runWith_mono {ρ π : ∀ A, N A → Parser T A}
    (hρπ : ∀ A (r : N A) w i x, ρ A r w i = some x → π A r w i = some x)
    {t : Term T N A} {w : Array T} {i : Nat} {x : Log × Outcome A}
    (h : runWith ρ t w i = some x) : runWith π t w i = some x := by
  induction t generalizing i with
  | pure b => exact h
  | empty => exact h
  | abort => exact h
  | expected l => exact h
  | item => exact h
  | position => exact h
  | bind p k ihp ihk =>
    simp only [runWith] at h ⊢
    split at h
    · simp at h
    · next hp =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ihp hp, ihk _ hy]
    · next hp => simpa [ihp hp] using h
    · next hp => simpa [ihp hp] using h
  | orElse p q ihp ihq =>
    simp only [runWith] at h ⊢
    split at h
    · next hp =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ihp hp, ihq hy]
    · next hne =>
      rw [ihp h]
      split
      · next heq => exact absurd (h.trans heq) (hne _)
      · rfl
  | quiet p ih =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [runWith, ih hy]
  | label l p ih =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [runWith, ih hy]
  | rule r => exact hρπ _ r _ _ _ h

theorem runRules_succ (g : Grammar T N) (n : Nat) :
    ∀ A (r : N A) w i x, runRules g n A r w i = some x → runRules g (n + 1) A r w i = some x := by
  induction n with
  | zero => intro _ _ _ _ _ h; simp [runRules] at h
  | succ n ih => intro _ _ _ _ _ h; exact runWith_mono ih h

/-- Once a parser has returned, more unfoldings do not change the result. -/
theorem run_le (g : Grammar T N) {n m : Nat} (hnm : n ≤ m)
    {t : Term T N A} {w : Array T} {i : Nat} {x : Log × Outcome A}
    (h : run g n t w i = some x) : run g m t w i = some x := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact runWith_mono (runRules_succ g _) ih

/-- A term returns at most one result. -/
theorem Returns.unique {g : Grammar T N} {t : Term T N A} {w : Array T} {i : Nat}
    {x y : Log × Outcome A} (hx : Returns g t w i x) (hy : Returns g t w i y) : x = y := by
  obtain ⟨n, hx⟩ := hx
  obtain ⟨m, hy⟩ := hy
  have hx := run_le g (Nat.le_max_left n m) hx
  have hy := run_le g (Nat.le_max_right n m) hy
  exact Option.some.inj (hx.symm.trans hy)

/-- If every rule name returns only what `Returns` allows, then so does every term. -/
theorem Returns.of_runWith {g : Grammar T N} {ρ : ∀ A, N A → Parser T A}
    (hρ : ∀ A (r : N A) w i x, ρ A r w i = some x → Returns g (.rule r) w i x)
    {t : Term T N A} {w : Array T} {i : Nat} {x : Log × Outcome A}
    (h : runWith ρ t w i = some x) : Returns g t w i x := by
  induction t generalizing i with
  | pure b => exact ⟨0, h⟩
  | empty => exact ⟨0, h⟩
  | abort => exact ⟨0, h⟩
  | expected l => exact ⟨0, h⟩
  | item => exact ⟨0, h⟩
  | position => exact ⟨0, h⟩
  | bind p k ihp ihk =>
    simp only [runWith] at h
    split at h
    · simp at h
    · next hp =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n₁, hp⟩ := ihp hp
      obtain ⟨n₂, hy⟩ := ihk _ hy
      have hp := run_le g (Nat.le_max_left n₁ n₂) hp
      have hy := run_le g (Nat.le_max_right n₁ n₂) hy
      exact ⟨max n₁ n₂, by simp only [run, runWith] at hp hy ⊢; simp [hp, hy]⟩
    · next hp =>
      obtain ⟨n, hp⟩ := ihp hp
      exact ⟨n, by simp only [run, runWith] at hp ⊢; simpa [hp] using h⟩
    · next hp =>
      obtain ⟨n, hp⟩ := ihp hp
      exact ⟨n, by simp only [run, runWith] at hp ⊢; simpa [hp] using h⟩
  | orElse p q ihp ihq =>
    simp only [runWith] at h
    split at h
    · next hp =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n₁, hp⟩ := ihp hp
      obtain ⟨n₂, hy⟩ := ihq hy
      have hp := run_le g (Nat.le_max_left n₁ n₂) hp
      have hy := run_le g (Nat.le_max_right n₁ n₂) hy
      exact ⟨max n₁ n₂, by simp only [run, runWith] at hp hy ⊢; simp [hp, hy]⟩
    · next hne =>
      obtain ⟨n, hp⟩ := ihp h
      refine ⟨n, ?_⟩
      simp only [run, runWith] at hp ⊢
      rw [hp]
      split
      · next heq => exact absurd (h.trans heq) (hne _)
      · rfl
  | quiet p ih =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, hy⟩ := ih hy
    exact ⟨n, by simp only [run, runWith] at hy ⊢; simp [hy]⟩
  | label l p ih =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, hy⟩ := ih hy
    exact ⟨n, by simp only [run, runWith] at hy ⊢; simp [hy]⟩
  | rule r => exact hρ _ r _ _ _ h

/-- **Fixed point.** A rule name returns the same as the term that the grammar assigns to it. -/
theorem Returns.rule_iff (g : Grammar T N) (r : N A)
    (w : Array T) (i : Nat) (x : Log × Outcome A) :
    Returns g (.rule r) w i x ↔ Returns g (g A r) w i x := by
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero => simp [run, runWith, runRules] at h
    | succ n => exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨n + 1, h⟩

/-- **Leastness.** Parsers that are closed under the grammar return whatever `Returns` says.
In particular, so does every solution of the equations of the grammar. -/
theorem Returns.least {g : Grammar T N} {ρ : ∀ A, N A → Parser T A}
    (hρ : ∀ A (r : N A) w i x, runWith ρ (g A r) w i = some x → ρ A r w i = some x)
    {t : Term T N A} {w : Array T} {i : Nat} {x : Log × Outcome A}
    (h : Returns g t w i x) : runWith ρ t w i = some x := by
  obtain ⟨n, h⟩ := h
  refine runWith_mono ?_ h
  clear h
  induction n with
  | zero => intro _ _ _ _ _ h; simp [runRules] at h
  | succ n ih => intro _ _ _ _ _ h; exact hρ _ _ _ _ _ (runWith_mono ih h)

/-- The equations of the grammar have a solution that returns exactly what `Returns` says.
By `Returns.least`, it is the least one. -/
theorem Returns.exists_solution (g : Grammar T N) :
    ∃ ρ : ∀ A, N A → Parser T A, (∀ A (r : N A), ρ A r = runWith ρ (g A r)) ∧
      ∀ A (t : Term T N A) w i x, runWith ρ t w i = some x ↔ Returns g t w i x := by
  classical
  let ρ : ∀ A, N A → Parser T A := fun _ r w i =>
    if h : ∃ x, Returns g (.rule r) w i x then some h.choose else none
  have hρ A (r : N A) w i x : ρ A r w i = some x ↔ Returns g (.rule r) w i x := by
    by_cases h : ∃ x, Returns g (.rule r) w i x
    · simp only [ρ, dite_eq_left h, Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, h.choose_spec.unique⟩
    · simp only [ρ, dite_eq_right h]
      exact ⟨fun e => by simp at e, fun hx => absurd ⟨x, hx⟩ h⟩
  have hall A (t : Term T N A) w i x : runWith ρ t w i = some x ↔ Returns g t w i x :=
    ⟨Returns.of_runWith fun _ _ _ _ _ h => (hρ _ _ _ _ _).mp h,
      fun ⟨n, h⟩ => runWith_mono (fun _ _ _ _ _ h => (hρ _ _ _ _ _).mpr ⟨n, h⟩) h⟩
  refine ⟨ρ, fun A r => ?_, hall⟩
  funext w i
  exact Option.ext fun x => (hρ ..).trans ((Returns.rule_iff ..).trans (hall ..).symm)

/-! ## Soundness -/

/-- The relation only relates positions inside the input, and never goes backwards. -/
theorem specWith_bounds {σ : ∀ A, N A → Rel T A}
    (hσ : ∀ A (r : N A) w i a j, σ A r w i a j → i ≤ j ∧ j ≤ w.size)
    {t : Term T N A} {w : Array T} {i j : Nat} {a : A}
    (h : specWith σ t w i a j) : i ≤ j ∧ j ≤ w.size := by
  induction t generalizing i j with
  | pure b => obtain ⟨_, rfl, hi⟩ := h; exact ⟨Nat.le_refl _, hi⟩
  | empty => exact h.elim
  | abort => exact h.elim
  | expected l => exact h.elim
  | item =>
    obtain ⟨hw, rfl⟩ := h
    obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp hw
    exact ⟨Nat.le_succ i, hi⟩
  | position => obtain ⟨_, rfl, hi⟩ := h; exact ⟨Nat.le_refl _, hi⟩
  | bind p k ihp ihk =>
    obtain ⟨b, m, hp, hk⟩ := h
    exact ⟨Nat.le_trans (ihp hp).1 (ihk b hk).1, (ihk b hk).2⟩
  | orElse p q ihp ihq => exact h.elim ihp ihq
  | quiet p ih => exact ih h
  | label l p ih => exact ih h
  | rule r => exact hσ _ r _ _ _ _ h

theorem specRules_bounds (g : Grammar T N) (n : Nat) :
    ∀ A (r : N A) w i a j, specRules g n A r w i a j → i ≤ j ∧ j ≤ w.size := by
  induction n with
  | zero => intro _ _ _ _ _ _ h; exact h.elim
  | succ n ih => intro _ _ _ _ _ _ h; exact specWith_bounds ih h

theorem Spec.bounds {g : Grammar T N} {t : Term T N A} {w : Array T} {i j : Nat} {a : A}
    (h : Spec g t w i a j) : i ≤ j ∧ j ≤ w.size :=
  let ⟨n, h⟩ := h
  specWith_bounds (specRules_bounds g n) h

/-- If the parsers of the rule names are sound, then so is the parser of every term. -/
theorem runWith_sound {σ : ∀ A, N A → Rel T A} {ρ : ∀ A, N A → Parser T A}
    (hσ : ∀ A (r : N A) w i a j, σ A r w i a j → i ≤ j ∧ j ≤ w.size)
    (hρ : ∀ A (r : N A) w i log a j, i ≤ w.size →
      ρ A r w i = some (log, .success a j) → σ A r w i a j)
    {t : Term T N A} {w : Array T} {i j : Nat} {log : Log} {a : A}
    (hi : i ≤ w.size) (h : runWith ρ t w i = some (log, .success a j)) :
    specWith σ t w i a j := by
  induction t generalizing i j log with
  | pure b =>
    simp only [runWith, Option.some.injEq, Prod.mk.injEq, Outcome.success.injEq] at h
    exact ⟨h.2.1.symm, h.2.2.symm, hi⟩
  | empty => simp [runWith] at h
  | abort => simp [runWith] at h
  | expected l => simp [runWith] at h
  | item =>
    simp only [runWith] at h
    split at h
    · next b hb =>
      simp only [Option.some.injEq, Prod.mk.injEq, Outcome.success.injEq] at h
      exact ⟨h.2.1 ▸ hb, h.2.2.symm⟩
    · simp at h
  | position =>
    simp only [runWith, Option.some.injEq, Prod.mk.injEq, Outcome.success.injEq] at h
    exact ⟨h.2.1.symm, h.2.2.symm, hi⟩
  | bind p k ihp ihk =>
    simp only [runWith] at h
    split at h
    · simp at h
    · next log₁ b m hp =>
      -- `p` succeeded and stopped at `m`, which is inside the input because its relation says so.
      have sp := ihp hi hp
      obtain ⟨⟨log₂, r⟩, hk, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      exact ⟨b, m, sp, ihk b (specWith_bounds hσ sp).2 hk⟩
    · simp at h
    · simp at h
  | orElse p q ihp ihq =>
    simp only [runWith] at h
    split at h
    · obtain ⟨⟨log₂, r⟩, hq, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      exact .inr (ihq hi hq)
    · exact .inl (ihp hi h)
  | quiet p ih =>
    obtain ⟨⟨log₁, r⟩, hp, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj heq
    exact ih hi hp
  | label l p ih =>
    obtain ⟨⟨log₁, r⟩, hp, heq⟩ := Option.map_eq_some_iff.mp h
    cases log₁ <;> (obtain ⟨-, rfl⟩ := Prod.mk.inj heq; exact ih hi hp)
  | rule r => exact hρ _ r _ _ _ _ _ hi h

/-- After `n` unfoldings, the parsers of the rule names are sound for their relations. -/
theorem runRules_sound (g : Grammar T N) (n : Nat) :
    ∀ A (r : N A) w i log a j, i ≤ w.size →
      runRules g n A r w i = some (log, .success a j) → specRules g n A r w i a j := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [runRules] at h
  | succ n ih => intro _ _ _ _ _ _ _ hi h; exact runWith_sound (specRules_bounds g n) ih hi h

/-- **Soundness.** Every success of the parser is allowed by `Spec`,
for every term of every grammar.
The start position must be inside the input, which is the precondition of parsers. -/
theorem soundness {g : Grammar T N} {t : Term T N A} {w : Array T} {i j : Nat} {log : Log} {a : A}
    (hi : i ≤ w.size) (h : Returns g t w i (log, .success a j)) : Spec g t w i a j :=
  let ⟨n, h⟩ := h
  ⟨n, runWith_sound (specRules_bounds g n) (runRules_sound g n) hi h⟩

/-- The parser never leaves the input, and never goes backwards. -/
theorem Returns.bounds {g : Grammar T N} {t : Term T N A} {w : Array T} {i j : Nat} {log : Log}
    {a : A} (hi : i ≤ w.size) (h : Returns g t w i (log, .success a j)) : i ≤ j ∧ j ≤ w.size :=
  (soundness hi h).bounds

/-- The join of two logs has the position of one of them. -/
theorem Log.join_position {x y : Log} {k : Nat} {X : Labels} (h : x.join y = some (k, X)) :
    (∃ X', x = some (k, X')) ∨ ∃ X', y = some (k, X') := by
  rcases x with _ | ⟨k₁, X₁⟩ <;> rcases y with _ | ⟨k₂, X₂⟩ <;> grind [Log.join]

/-- If the logs of the rule names stay between the start position and the end of the input,
then so do the logs of every term. -/
theorem run_log_bounds {g : Grammar T N} {n : Nat}
    (hg : ∀ A (r : N A) w i k X o, i ≤ w.size →
      runRules g n A r w i = some (some (k, X), o) → i ≤ k ∧ k ≤ w.size)
    {t : Term T N A} {w : Array T} {i k : Nat} {X : Labels} {o : Outcome A}
    (hi : i ≤ w.size) (h : run g n t w i = some (some (k, X), o)) : i ≤ k ∧ k ≤ w.size := by
  induction t generalizing i k X with
  | pure b => simp [run, runWith] at h
  | empty => simp [run, runWith] at h
  | abort => simp [run, runWith] at h
  | expected l =>
    simp only [run, runWith, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.1 ▸ ⟨Nat.le_refl i, hi⟩
  | item => simp only [run, runWith] at h; split at h <;> simp at h
  | position => simp [run, runWith] at h
  | bind p q ihp ihq =>
    simp only [run, runWith] at h
    split at h
    · simp at h
    · next log b m hp =>
      -- `q` starts at `m`, where `p` stopped, so its log is not before `i` either.
      have ⟨him, hm⟩ := Returns.bounds hi ⟨n, hp⟩
      obtain ⟨⟨log', o'⟩, hq, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hlog, -⟩ := Prod.mk.inj heq
      rcases Log.join_position hlog with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ihp hi hp
      · have ⟨hmk, hk⟩ := ihq b hm hq
        exact ⟨Nat.le_trans him hmk, hk⟩
    · next hp =>
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact ihp hi hp
    · next hp =>
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact ihp hi hp
  | orElse p q ihp ihq =>
    simp only [run, runWith] at h
    split at h
    · next hp =>
      obtain ⟨⟨log', o'⟩, hq, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hlog, -⟩ := Prod.mk.inj heq
      rcases Log.join_position hlog with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ihp hi hp
      · exact ihq hi hq
    · exact ihp hi h
  | quiet p ih =>
    obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp h
    simp at heq
  | label l p ih =>
    obtain ⟨⟨_ | ⟨k', X'⟩, o'⟩, hp, heq⟩ := Option.map_eq_some_iff.mp h
    · simp at heq
    · -- `label` changes the labels, but not the position.
      simp only [Prod.mk.injEq, Option.some.injEq] at heq
      exact heq.1.1 ▸ ih hi hp
  | rule r => exact hg _ r _ _ _ _ _ hi h

/-- **Bounds of logs.** Whether the parser succeeds or fails, the position of its log
is inside the input and not before the start. So errors never point outside the input. -/
theorem Returns.log_bounds {g : Grammar T N} {t : Term T N A} {w : Array T} {i k : Nat}
    {X : Labels} {o : Outcome A} (hi : i ≤ w.size) (h : Returns g t w i (some (k, X), o)) :
    i ≤ k ∧ k ≤ w.size := by
  obtain ⟨n, h⟩ := h
  refine run_log_bounds ?_ hi h
  clear h hi
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [runRules] at h
  | succ n ih => intro _ _ _ _ _ _ _ hi h; exact run_log_bounds ih hi h

/-- For terms without rule names. -/
inductive NoRule : Type → Type

def noRules : Grammar T NoRule := fun _ r => nomatch r

/-- Without rule names, every term returns: divergence only comes from recursion. -/
theorem noRules_returns (t : Term T NoRule A) (w : Array T) (i : Nat) :
    ∃ x, Returns noRules t w i x := by
  suffices h : ∃ x, run noRules 0 t w i = some x from
    let ⟨x, h⟩ := h
    ⟨x, 0, h⟩
  induction t generalizing i with
  | pure a => exact ⟨_, rfl⟩
  | empty => exact ⟨_, rfl⟩
  | abort => exact ⟨_, rfl⟩
  | expected l => exact ⟨_, rfl⟩
  | item => simp only [run, runWith]; split <;> exact ⟨_, rfl⟩
  | position => exact ⟨_, rfl⟩
  | bind p k ihp ihk =>
    obtain ⟨⟨log, r⟩, hp⟩ := ihp i
    simp only [run, runWith] at hp ihk ⊢
    rw [hp]
    cases r with
    | success a j => obtain ⟨y, hy⟩ := ihk a j; exact ⟨_, by simp only [hy, Option.map_some]; rfl⟩
    | recoverable => exact ⟨_, rfl⟩
    | committed => exact ⟨_, rfl⟩
  | orElse p q ihp ihq =>
    obtain ⟨⟨log, r⟩, hp⟩ := ihp i
    obtain ⟨y, hq⟩ := ihq i
    simp only [run, runWith] at hp hq ⊢
    rw [hp]
    cases r with
    | success a j => exact ⟨_, rfl⟩
    | recoverable => exact ⟨_, by simp only [hq, Option.map_some]; rfl⟩
    | committed => exact ⟨_, rfl⟩
  | quiet p ih =>
    obtain ⟨y, hy⟩ := ih i
    simp only [run, runWith] at hy ⊢
    exact ⟨_, by rw [hy]; rfl⟩
  | label l p ih =>
    obtain ⟨y, hy⟩ := ih i
    simp only [run, runWith] at hy ⊢
    exact ⟨_, by rw [hy]; rfl⟩
  | rule r => nomatch r

/-- The converse of soundness fails: `1` is allowed by `Spec`, but never returned. -/
theorem not_complete :
    ∃ (t : Term Char NoRule Nat) (w : Array Char) (a j : Nat),
      Spec noRules t w 0 a j ∧ ∀ log, ¬ Returns noRules t w 0 (log, .success a j) :=
  ⟨.orElse (.pure 0) (.pure 1), #[], 1, 0, ⟨0, .inr ⟨rfl, rfl, Nat.le_refl _⟩⟩,
    fun _ ⟨_, h⟩ => by simp [run, runWith] at h⟩

/-! ## Derived terms

Soundness needs no extra proof for these, because they are ordinary terms. -/

namespace Term

variable {T : Type} {N : Type → Type} {A B : Type}

def must (p : Term T N A) : Term T N A := .orElse p .abort

def satisfy (l : Label) (f : T → Bool) : Term T N T :=
  .orElse (.bind .item fun t => if f t then .pure t else .empty) (.expected l)

def optional (p : Term T N A) : Term T N (Option A) :=
  .orElse (.bind p fun a => .pure (some a)) (.pure none)

def not (p : Term T N A) : Term T N Unit :=
  .quiet (.bind (optional p) fun
    | none => .pure ()
    | some _ => .empty)

def eof : Term T N Unit := .orElse (not .item) (.expected "end of input")

def «opaque» (l : Label) (p : Term T N A) : Term T N A := .orElse (.expected l) (.quiet p)

/-- `some p`, given the term for `many p`. -/
def someOf (p : Term T N A) (many : Term T N (List A)) : Term T N (List A) :=
  .bind p fun x => .bind many fun xs => .pure (x :: xs)

/-- The body of `many p`. To use `many p` in a grammar, add a rule name for it,
and assign `manyBody p (.rule r)` to that name `r`. -/
def manyBody (p : Term T N A) (many : Term T N (List A)) : Term T N (List A) :=
  .orElse (someOf p many) (.pure [])

/-- Exactly `n` repetitions of `p`. This needs no rule name, because `n` is fixed. -/
def count (n : Nat) (p : Term T N A) : Term T N (List A) :=
  match n with
  | 0 => .pure []
  | n + 1 => someOf p (count n p)

/-- The body of `manyTill p finish`: repeats `p` until `finish` succeeds. To use it in a grammar,
add a rule name `r`, assign `manyTillBody p finish (.rule r)` to it, and use `.rule r`. -/
def manyTillBody (p : Term T N A) (finish : Term T N B) (manyTill : Term T N (List A)) :
    Term T N (List A) :=
  .orElse (.bind finish fun _ => .pure []) (someOf p manyTill)

end Term

/-- If `p` succeeds at `i` without consuming input, `many p` diverges at `i`. -/
theorem many_diverges {g : Grammar T N} {p : Term T N A} {r : N (List A)}
    (hr : g _ r = .manyBody p (.rule r)) {w : Array T} {i : Nat} {log : Log} {a : A}
    (hp : Returns g p w i (log, .success a i)) (x) : ¬ Returns g (.rule r) w i x := by
  rintro ⟨n, h⟩
  induction n generalizing x with
  | zero => simp [run, runWith, runRules] at h
  | succ n ih =>
    have hn : runRules g n _ r w i = none := Option.eq_none_iff_forall_ne_some.mpr ih
    simp only [run, runWith, runRules, hr, Term.manyBody, Term.someOf] at h
    cases hq : runWith (runRules g n) p w i with
    | none => simp [hq] at h
    | some y =>
      obtain rfl := Returns.unique ⟨n, hq⟩ hp
      simp [hq, hn] at h

/-- **Termination of `many`.** If `p` returns at every position from `i` on, and never succeeds
without consuming input there, `many p` returns at `i`. -/
theorem many_terminates {g : Grammar T N} {p : Term T N A} {r : N (List A)}
    (hr : g _ r = .manyBody p (.rule r)) {w : Array T} {i : Nat} (hi : i ≤ w.size)
    (hp : ∀ k, i ≤ k → k ≤ w.size →
      ∃ log o, Returns g p w k (log, o) ∧ ∀ a, o ≠ .success a k) :
    ∃ x, Returns g (.rule r) w i x := by
  -- Every iteration leaves less input.
  induction hd : w.size - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    subst hd
    suffices h : ∃ n x, run g n (.manyBody p (.rule r)) w i = some x from
      let ⟨n, x, h⟩ := h
      ⟨x, (Returns.rule_iff ..).mpr ⟨n, hr ▸ h⟩⟩
    obtain ⟨log, o, hq, hne⟩ := hp i (Nat.le_refl i) hi
    cases o with
    | success a j =>
      have ⟨hij, hj⟩ := hq.bounds hi
      have hlt : i < j := Nat.lt_of_le_of_ne hij fun e => hne a (e ▸ rfl)
      obtain ⟨⟨log', o⟩, m, hm⟩ :=
        ih (w.size - j) (by omega) hj (fun k hk => hp k (Nat.le_trans hij hk)) rfl
      obtain ⟨n, hq⟩ := hq
      have hq := run_le g (Nat.le_max_left n m) hq
      have hm := run_le g (Nat.le_max_right n m) hm
      refine ⟨max n m, ?_⟩
      simp only [run, runWith] at hq hm
      cases o <;> simp [run, runWith, Term.manyBody, Term.someOf, hq, hm]
    | recoverable =>
      obtain ⟨n, hq⟩ := hq
      simp only [run] at hq
      exact ⟨n, by simp [run, runWith, Term.manyBody, Term.someOf, hq]⟩
    | committed =>
      obtain ⟨n, hq⟩ := hq
      simp only [run] at hq
      exact ⟨n, by simp [run, runWith, Term.manyBody, Term.someOf, hq]⟩

/-- `many p` never fails recoverably, whatever `p` is. -/
theorem many_not_recoverable {g : Grammar T N} {p : Term T N A} {r : N (List A)}
    (hr : g _ r = .manyBody p (.rule r)) {w : Array T} {i : Nat} (log : Log) :
    ¬ Returns g (.rule r) w i (log, .recoverable) := by
  intro h
  obtain ⟨n, h⟩ := hr ▸ (Returns.rule_iff ..).mp h
  simp only [run, Term.manyBody, runWith] at h
  split at h
  · simp at h
  · next hne => exact hne _ h

/-! ## Examples -/

section Examples

variable {N : Type → Type}

/-- Makes a result comparable and printable. -/
private def view {A : Type} :
    Option (Log × Outcome A) → Option (Nat × List Label) × String × Option (A × Nat)
  | none => (none, "not returned", none)
  | some (log, r) =>
    (log.map fun (k, x) => (k, x.toList),
      match r with
      | .success a j => ("success", some (a, j))
      | .recoverable => ("recoverable", none)
      | .committed => ("committed", none))

/-- Runs a term without rule names. -/
private def run₀ {A : Type} (t : Term Char NoRule A) := run noRules 0 t

private def digit : Term Char N Char := .satisfy "digit" Char.isDigit
private def minus : Term Char N Char := .satisfy "-" (· == '-')

-- `digit` on "7x"
#guard view (run₀ digit #['7', 'x'] 0) == (none, "success", some ('7', 1))
#guard view (run₀ digit #['7', 'x'] 1) == (some (1, ["digit"]), "recoverable", none)

-- An optional "-" and a digit, on "x". The label of the skipped "-" is kept.
#guard view (run₀ (.bind (.optional minus) fun _ => digit) #['x'] 0)
  == (some (0, ["-", "digit"]), "recoverable", none)

-- `label` renames only the start position, while `opaque` hides everything.
private def twoDigits : Term Char N Char := .bind digit fun _ => digit
#guard view (run₀ (.label "number" twoDigits) #['x'] 0)
  == (some (0, ["number"]), "recoverable", none)
#guard view (run₀ (.label "number" twoDigits) #['7', 'x'] 0)
  == (some (1, ["digit"]), "recoverable", none)
#guard view (run₀ (.«opaque» "number" twoDigits) #['7', 'x'] 0)
  == (some (0, ["number"]), "recoverable", none)

-- `position` returns where it runs, also at the end of the input.
#guard view (run₀ (.bind digit fun _ => .position) #['7'] 0) == (none, "success", some (1, 1))

-- The farther log is kept, whichever branch it comes from.
#guard view (run₀ (.orElse twoDigits minus) #['7', 'x'] 0)
  == (some (1, ["digit"]), "recoverable", none)
#guard view (run₀ (.orElse minus twoDigits) #['7', 'x'] 0)
  == (some (1, ["digit"]), "recoverable", none)

-- A committed failure inside `not` goes through.
#guard view (run₀ (.not (.must digit)) #['x'] 0) == (none, "committed", none)

/-! ### Repetition -/

private inductive ManyRule : Type → Type
  | digits : ManyRule (List Char)
  | units : ManyRule (List Unit)

private def manyGrammar : Grammar Char ManyRule
  | _, .digits => .manyBody digit (.rule .digits)
  | _, .units => .manyBody (.pure ()) (.rule .units)

-- One unfolding is needed for each digit, and one more to find out that there are none left.
#guard view (run manyGrammar 2 (.rule .digits) #['1', '2', 'x'] 0) == (none, "not returned", none)
#guard view (run manyGrammar 3 (.rule .digits) #['1', '2', 'x'] 0)
  == (some (2, ["digit"]), "success", some (['1', '2'], 2))
#guard view (run manyGrammar 9 (.rule .digits) #['1', '2', 'x'] 0)
  == (some (2, ["digit"]), "success", some (['1', '2'], 2))
#guard view (run manyGrammar 9 (.rule .digits) #['x'] 0)
  == (some (0, ["digit"]), "success", some ([], 0))
#guard view (run manyGrammar 9 (.someOf digit (.rule .digits)) #['x'] 0)
  == (some (0, ["digit"]), "recoverable", none)

/-- Repeating a term that succeeds without consuming input diverges. -/
example (w : Array Char) (i : Nat) (x) : ¬ Returns manyGrammar (.rule .units) w i x :=
  many_diverges rfl ⟨0, rfl⟩ x

/-- Repeating `digit` returns on every input, because `digit` consumes a character. -/
example (w : Array Char) (i : Nat) (hi : i ≤ w.size) :
    ∃ x, Returns manyGrammar (.rule .digits) w i x := by
  refine many_terminates rfl hi fun k _ _ => ?_
  cases hw : w[k]? with
  | none =>
    exact ⟨_, .recoverable, ⟨0, by simp [run, runWith, digit, Term.satisfy, hw]; rfl⟩, by simp⟩
  | some c =>
    cases hc : c.isDigit with
    | false =>
      exact ⟨_, .recoverable,
        ⟨0, by simp [run, runWith, digit, Term.satisfy, hw, hc]; rfl⟩, by simp⟩
    | true =>
      exact ⟨_, .success c (k + 1),
        ⟨0, by simp [run, runWith, digit, Term.satisfy, hw, hc]; rfl⟩, by simp⟩

/-! ### Left recursion

`expr = (expr, then "+" and a digit) ⊕ digit` diverges as a parser, but still has a relation. -/

private inductive ExprRule : Type → Type
  | expr : ExprRule (List Char)

private def exprGrammar : Grammar Char ExprRule
  | _, .expr =>
    .orElse
      (.bind (.rule .expr) fun xs =>
        .bind (.satisfy "+" (· == '+')) fun _ => .bind digit fun x => .pure (xs ++ [x]))
      (.bind digit fun x => .pure [x])

/-- The parser never returns, whatever the input is. -/
example (w : Array Char) (i : Nat) (x) : ¬ Returns exprGrammar (.rule .expr) w i x := by
  rintro ⟨n, h⟩
  induction n generalizing x with
  | zero => simp [run, runWith, runRules] at h
  | succ n ih =>
    have hn : runRules exprGrammar n _ .expr w i = none :=
      Option.eq_none_iff_forall_ne_some.mpr ih
    simp [run, runWith, runRules, exprGrammar, hn] at h

/-- The relation still contains both `1` and `1+2`. -/
example : Spec exprGrammar (.rule .expr) #['1', '+', '2'] 0 ['1'] 1
    ∧ Spec exprGrammar (.rule .expr) #['1', '+', '2'] 0 ['1', '2'] 3 := by
  have hd {n : Nat} {w : Array Char} {i : Nat} {c : Char} {f : Char → Bool} {l : Label}
      (hc : w[i]? = some c) (hf : f c = true) :
      specWith (specRules exprGrammar n) (.satisfy l f) w i c (i + 1) := by
    obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp hc
    exact .inl ⟨c, i + 1, ⟨hc, rfl⟩, by simp only [hf]; exact ⟨rfl, rfl, hi⟩⟩
  have h₁ : specRules exprGrammar 1 _ .expr #['1', '+', '2'] 0 ['1'] 1 :=
    .inr ⟨'1', 1, hd rfl rfl, rfl, rfl, by simp⟩
  exact ⟨⟨1, h₁⟩,
    ⟨2, .inl ⟨['1'], 1, h₁, '+', 2, hd rfl rfl, '2', 3, hd rfl rfl, rfl, rfl, by simp⟩⟩⟩

end Examples

end Sectio
