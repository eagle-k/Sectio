import Sectio.Completeness
import Sectio.Termination

/-!
# Completeness from a condition on the grammar, close to LL(1)

`Lossless` is a condition on one run, so it has to be shown for every input. This file gives a
condition on the grammar alone (`OrderedLL1`), and shows that it implies `Lossless` on every input
(`OrderedLL1.lossless`).

In `p >>= k`, the grammar after `p` is hidden in the function `k`. So the condition is stated for
terms without `>>=` (`AppTerm`), whose structure is visible before they run. There, a value never
decides what is read next. Lookahead (`not` and `eof`) is not covered either.

The condition has two parts:

- **Choices** (`Ordered`). In `p ⊕ q`, whenever the parser may stay in `p`, `q` has no needed
  result. The parser never looks ahead, so if `p` can succeed or commit without reading a token,
  it may stay in `p` whatever the next token is.
- **No left recursion.** Otherwise the parser may diverge, even if there are no choices (`loop`).
  This part alone is enough for termination (`NoLeftRecursion.returns`).

`Ordered` is close to the usual LL(1) condition on a choice (`Disjoint`), but neither implies the
other in general. Let `C` be the set of what may follow the choice.

- If `C` is not empty, `Ordered` implies `Disjoint` (`Ordered.disjoint`).
- If `C` is empty, `Ordered` allows both sides to be nullable, and `Disjoint` does not
  (`ordered_not_disjoint`). Nothing is lost, because no result is needed.
- `Disjoint` does not imply `Ordered`, because it ignores the order of the sides. It is not enough
  for completeness (`ll1_not_sufficient`). If neither side can commit without reading a token,
  `Ordered` holds in one of the two orders (`Ordered.or_swap`).

Neither the rules nor the kinds of tokens have to be finite. They matter in two other places:

- With finitely many rules, "no left recursion" means that no rule calls itself, directly or through
  other rules, before reading a token. With infinitely many, a chain of calls may also be endless
  without a cycle (`chain`), so the condition asks for well-foundedness.
- To decide the condition by computation, both should be finite, or the sets of tokens should have
  a finite representation. No decision procedure is given here.

The condition is sufficient, but not necessary (`orderedLL1_not_necessary`).
-/

namespace Sectio

/-! ## Terms without `>>=` -/

/-- Terms whose structure does not depend on values. `token l f` reads one token in the set `f`.
It is a form of its own, because `Term.satisfy` is defined with `>>=`. -/
inductive AppTerm (T : Type) (N : Type → Type) : Type → Type 1 where
  | pure {A : Type} (a : A) : AppTerm T N A
  | empty {A : Type} : AppTerm T N A
  | abort {A : Type} : AppTerm T N A
  | expected {A : Type} (l : Label) : AppTerm T N A
  | position : AppTerm T N Nat
  | token (l : Label) (f : T → Bool) : AppTerm T N T
  | map {A B : Type} (f : A → B) (p : AppTerm T N A) : AppTerm T N B
  | map2 {A B C : Type} (f : A → B → C) (p : AppTerm T N A) (q : AppTerm T N B) : AppTerm T N C
  | orElse {A : Type} (p q : AppTerm T N A) : AppTerm T N A
  | quiet {A : Type} (p : AppTerm T N A) : AppTerm T N A
  | label {A : Type} (l : Label) (p : AppTerm T N A) : AppTerm T N A
  | rule {A : Type} (r : N A) : AppTerm T N A

abbrev AppGrammar (T : Type) (N : Type → Type) := ∀ A, N A → AppTerm T N A

variable {T : Type} {N : Type → Type} {A B : Type}

/-- Both meanings of an `AppTerm` are those of this term. -/
def AppTerm.toTerm {A : Type} : AppTerm T N A → Term T N A
  | .pure a => .pure a
  | .empty => .empty
  | .abort => .abort
  | .expected l => .expected l
  | .position => .position
  | .token l f => .satisfy l f
  | .map f p => .bind p.toTerm fun a => .pure (f a)
  | .map2 f p q => .bind p.toTerm fun a => .bind q.toTerm fun b => .pure (f a b)
  | .orElse p q => .orElse p.toTerm q.toTerm
  | .quiet p => .quiet p.toTerm
  | .label l p => .label l p.toTerm
  | .rule r => .rule r

def AppGrammar.toGrammar (g : AppGrammar T N) : Grammar T N := fun _ r => (g _ r).toTerm

namespace AppTerm

def must (p : AppTerm T N A) : AppTerm T N A := .orElse p .abort

/-- The body of `many p`, as in `Term.manyBody`. -/
def manyBody (p : AppTerm T N A) (many : AppTerm T N (List A)) : AppTerm T N (List A) :=
  .orElse (.map2 List.cons p many) (.pure [])

theorem manyBody_toTerm (p : AppTerm T N A) (many : AppTerm T N (List A)) :
    (manyBody p many).toTerm = .manyBody p.toTerm many.toTerm := rfl

end AppTerm

/-! ## What a term can do before reading a token

What a term does at its start depends on the rules that it calls. These facts about the rules are
collected in a table. A table that covers the grammar may contain too much, but not too little.
The smallest one consists of the usual sets NULLABLE, FIRST and FOLLOW, and of a similar set for
`abort`. It is the natural choice, because a table that contains more only rules out more choices.
The theorems hold for every table that covers the grammar. -/

/-- A set of next tokens. `none` is the end of the input. -/
abbrev Next (T : Type) := Option T → Prop

/-- Facts about the rules. -/
structure Table (T : Type) (N : Type → Type) where
  /-- The rule may succeed without reading a token. -/
  nullable : ∀ {A}, N A → Prop
  /-- FIRST: the first tokens that the rule may read. -/
  first : ∀ {A}, N A → T → Prop
  /-- The rule may fail with a commitment without reading a token. -/
  aborts : ∀ {A}, N A → Prop
  /-- FOLLOW: what may come after the rule. -/
  follow : ∀ {A}, N A → Next T

namespace AppTerm

/-- `p` may succeed without reading a token. -/
def Nullable (τ : Table T N) {A : Type} : AppTerm T N A → Prop
  | .pure _ | .position => True
  | .empty | .abort | .expected _ | .token _ _ => False
  | .map _ p | .quiet p | .label _ p => p.Nullable τ
  | .map2 _ p q => p.Nullable τ ∧ q.Nullable τ
  | .orElse p q => p.Nullable τ ∨ q.Nullable τ
  | .rule r => τ.nullable r

/-- `t` may be the first token that `p` reads. -/
def First (τ : Table T N) {A : Type} : AppTerm T N A → T → Prop
  | .pure _, _ | .position, _ | .empty, _ | .abort, _ | .expected _, _ => False
  | .token _ f, t => f t = true
  | .map _ p, t | .quiet p, t | .label _ p, t => p.First τ t
  | .map2 _ p q, t => p.First τ t ∨ p.Nullable τ ∧ q.First τ t
  | .orElse p q, t => p.First τ t ∨ q.First τ t
  | .rule r, t => τ.first r t

/-- `p` may fail with a commitment without reading a token. -/
def Aborts (τ : Table T N) {A : Type} : AppTerm T N A → Prop
  | .abort => True
  | .pure _ | .position | .empty | .expected _ | .token _ _ => False
  | .map _ p | .quiet p | .label _ p => p.Aborts τ
  | .map2 _ p q => p.Aborts τ ∨ p.Nullable τ ∧ q.Aborts τ
  | .orElse p q => p.Aborts τ ∨ q.Aborts τ
  | .rule r => τ.aborts r

/-- `p` may call the rule `r` before reading a token. Calls inside other rules do not count. -/
def LeftCalls (τ : Table T N) {A : Type} : AppTerm T N A → (Σ B, N B) → Prop
  | .pure _, _ | .position, _ | .empty, _ | .abort, _ | .expected _, _ | .token _ _, _ => False
  | .map _ p, r | .quiet p, r | .label _ p, r => p.LeftCalls τ r
  | .map2 _ p q, r => p.LeftCalls τ r ∨ p.Nullable τ ∧ q.LeftCalls τ r
  | .orElse p q, r => p.LeftCalls τ r ∨ q.LeftCalls τ r
  | .rule r', r => r = ⟨_, r'⟩

/-- The next tokens with which `p` can have a result that is followed by `C`. -/
def Predict (τ : Table T N) (p : AppTerm T N A) (C : Next T) : Next T :=
  fun o => (∃ t, o = some t ∧ p.First τ t) ∨ p.Nullable τ ∧ C o

/-- The next tokens with which `p` may do anything else than fail recoverably. If `p` can succeed
or commit without reading a token, these are all tokens, because the parser does not look ahead. -/
def Starts (τ : Table T N) (p : AppTerm T N A) : Next T :=
  fun o => (∃ t, o = some t ∧ p.First τ t) ∨ p.Nullable τ ∨ p.Aborts τ

end AppTerm

/-- The table contains at least what the terms of the rules do. -/
structure Table.Covers (τ : Table T N) (g : AppGrammar T N) : Prop where
  nullable : ∀ {A} (r : N A), (g A r).Nullable τ → τ.nullable r
  first : ∀ {A} (r : N A) t, (g A r).First τ t → τ.first r t
  aborts : ∀ {A} (r : N A), (g A r).Aborts τ → τ.aborts r

/-! ## The condition -/

/-- The condition on a choice `p ⊕ q` that is followed by `C`: whenever the parser may stay in `p`,
`q` has no needed result. -/
def Ordered (τ : Table T N) (p q : AppTerm T N A) (C : Next T) : Prop :=
  ∀ o, p.Starts τ o → ¬ q.Predict τ C o

/-- If `p` is followed by `C`, every choice in `p` satisfies the condition, and the table contains
what follows the rules in `p`. -/
def AppTerm.Choices (τ : Table T N) {A : Type} : AppTerm T N A → Next T → Prop
  | .pure _, _ | .empty, _ | .abort, _ | .expected _, _ | .position, _ | .token _ _, _ => True
  | .map _ p, C | .quiet p, C | .label _ p, C => p.Choices τ C
  | .map2 _ p q, C => p.Choices τ (q.Predict τ C) ∧ q.Choices τ C
  | .orElse p q, C => p.Choices τ C ∧ q.Choices τ C ∧ Ordered τ p q C
  | .rule r, C => ∀ o, C o → τ.follow r o

/-- Chains of calls without reading a token always end. -/
def NoLeftRecursion (τ : Table T N) (g : AppGrammar T N) : Prop :=
  WellFounded fun r' r : Σ A, N A => (g _ r.2).LeftCalls τ r'

/-- It is enough to number the rules so that every call before reading a token goes to a rule with
a smaller number. -/
theorem NoLeftRecursion.of_rank {τ : Table T N} {g : AppGrammar T N} (rank : ∀ {A}, N A → Nat)
    (h : ∀ {A} (r : N A) r', (g A r).LeftCalls τ r' → rank r'.2 < rank r) :
    NoLeftRecursion τ g :=
  Subrelation.wf (fun {_ r} hr => h r.2 _ hr)
    (InvImage.wf (fun r : Σ A, N A => rank r.2) Nat.lt_wfRel.wf)

/-- **The condition on the grammar**, where `p` reads the whole input. It does not mention any
input. All rules have to satisfy it, including those that `p` never reaches. -/
def OrderedLL1 (g : AppGrammar T N) (p : AppTerm T N A) : Prop :=
  ∃ τ : Table T N, τ.Covers g ∧ p.Choices τ (· = none) ∧
    (∀ A (r : N A), (g A r).Choices τ (τ.follow r)) ∧ NoLeftRecursion τ g

/-! ### Comparison with LL(1) -/

/-- The usual LL(1) condition on a choice. It does not depend on the order of the sides. -/
def Disjoint (τ : Table T N) (p q : AppTerm T N A) (C : Next T) : Prop :=
  (∀ o, ¬ (p.Predict τ C o ∧ q.Predict τ C o)) ∧ ¬ (p.Nullable τ ∧ q.Nullable τ)

/-- If something may follow the choice, the condition implies the usual one. -/
theorem Ordered.disjoint {τ : Table T N} {p q : AppTerm T N A} {C : Next T}
    (h : Ordered τ p q C) (hC : ∃ o, C o) : Disjoint τ p q C := by
  refine ⟨fun o ⟨hp, hq⟩ => h o (hp.imp id fun hp => .inl hp.1) hq, fun ⟨hp, hq⟩ => ?_⟩
  obtain ⟨o, ho⟩ := hC
  exact h o (.inr (.inl hp)) (.inr ⟨hq, ho⟩)

/-- If nothing may follow the choice, the condition does not imply the usual one: both sides of
`pure 0 ⊕ pure 1` are nullable, but none of their results is needed. -/
theorem ordered_not_disjoint (τ : Table T N) :
    Ordered τ (.pure 0) (.pure 1) (fun _ => False) ∧
      ¬ Disjoint τ (.pure 0) (.pure 1) (fun _ => False) := by
  simp [Ordered, Disjoint, AppTerm.Predict, AppTerm.First, AppTerm.Nullable]

/-- The LL(1) condition is enough if the left side cannot succeed or commit at once. -/
theorem Ordered.of_disjoint {τ : Table T N} {p q : AppTerm T N A} {C : Next T}
    (h : Disjoint τ p q C) (hn : ¬ p.Nullable τ) (ha : ¬ p.Aborts τ) : Ordered τ p q C := by
  rintro o (hp | hp | hp) hq
  · exact h.1 o ⟨.inl hp, hq⟩
  · exact hn hp
  · exact ha hp

/-- Without `abort`, an LL(1) choice satisfies the condition in one of the two orders.
`Spec` does not depend on the order. -/
theorem Ordered.or_swap {τ : Table T N} {p q : AppTerm T N A} {C : Next T}
    (h : Disjoint τ p q C) (hp : ¬ p.Aborts τ) (hq : ¬ q.Aborts τ) :
    Ordered τ p q C ∨ Ordered τ q p C := by
  by_cases hn : p.Nullable τ
  · exact .inr (.of_disjoint ⟨fun o ho => h.1 o ho.symm, fun hn => h.2 hn.symm⟩
      (fun hn' => h.2 ⟨hn, hn'⟩) hq)
  · exact .inl (.of_disjoint h hn hp)

/-! ## Tables that cover the grammar -/

variable {g : AppGrammar T N} {τ : Table T N} {w : Array T}

/-- A result that reads nothing needs `Nullable`, and any other one starts with a token in FIRST. -/
theorem Spec.nullable_or_first (hτ : τ.Covers g) {p : AppTerm T N A} {i j : Nat} {a : A}
    (h : Spec g.toGrammar p.toTerm w i a j) :
    (p.Nullable τ ∧ j = i) ∨ (i < j ∧ ∃ t, w[i]? = some t ∧ p.First τ t) := by
  obtain ⟨n, h⟩ := h
  induction n generalizing A i j with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    induction p generalizing i j with
    | pure b => exact .inl ⟨trivial, h.2.1⟩
    | empty => exact h.elim
    | abort => exact h.elim
    | expected l => exact h.elim
    | position => exact .inl ⟨trivial, h.2.1⟩
    | token l f =>
      obtain ⟨hw, hf, rfl⟩ := Spec.satisfy_iff.mp ⟨_, h⟩
      exact .inr ⟨Nat.lt_succ_self i, _, hw, hf⟩
    | map f p ihp =>
      obtain ⟨b, m, hp, -, rfl, -⟩ := h
      exact ihp hp
    | map2 f p q ihp ihq =>
      obtain ⟨b, m, hp, c, m', hq, -, rfl, -⟩ := h
      rcases ihp hp with ⟨hn, rfl⟩ | ⟨him, t, hw, h⟩
      · exact (ihq hq).imp (fun h => ⟨⟨hn, h.1⟩, h.2⟩)
          fun ⟨hij, t, hw, h⟩ => ⟨hij, t, hw, .inr ⟨hn, h⟩⟩
      · exact .inr ⟨Nat.lt_of_lt_of_le him (Spec.bounds ⟨_, hq⟩).1, t, hw, .inl h⟩
    | orElse p q ihp ihq =>
      rcases h with h | h
      · exact (ihp h).imp (fun h => ⟨.inl h.1, h.2⟩) fun ⟨hij, t, hw, h⟩ => ⟨hij, t, hw, .inl h⟩
      · exact (ihq h).imp (fun h => ⟨.inr h.1, h.2⟩) fun ⟨hij, t, hw, h⟩ => ⟨hij, t, hw, .inr h⟩
    | quiet p ihp =>
      exact ihp h
    | label l p ihp =>
      exact ihp h
    | rule r =>
      first
      | exact h.elim
      | exact (ih h).imp (fun h => ⟨hτ.nullable _ h.1, h.2⟩)
          fun ⟨hij, t, hw, h⟩ => ⟨hij, t, hw, hτ.first _ _ h⟩

/-- If `p` has a result that is followed by `C`, `Predict` contains the next token. -/
theorem Spec.predict (hτ : τ.Covers g) {p : AppTerm T N A} {C : Next T} {i j : Nat} {a : A}
    (h : Spec g.toGrammar p.toTerm w i a j) (hC : C w[j]?) : p.Predict τ C w[i]? := by
  rcases h.nullable_or_first hτ with ⟨hn, rfl⟩ | ⟨-, h⟩
  · exact .inr ⟨hn, hC⟩
  · exact .inl h

/-- A commitment that has read nothing needs `Aborts`, and any other one starts with a token
in FIRST. -/
theorem Returns.aborts_or_first (hτ : τ.Covers g) {p : AppTerm T N A} {i : Nat} {log : Log}
    (hi : i ≤ w.size) (h : Returns g.toGrammar p.toTerm w i (log, .committed)) :
    p.Aborts τ ∨ ∃ t, w[i]? = some t ∧ p.First τ t := by
  obtain ⟨n, h⟩ := h
  induction n generalizing A i log with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    induction p generalizing i log with
    | pure b => simp [run, runWith, AppTerm.toTerm] at h
    | empty => simp [run, runWith, AppTerm.toTerm] at h
    | abort => exact .inl trivial
    | expected l => simp [run, runWith, AppTerm.toTerm] at h
    | position => simp [run, runWith, AppTerm.toTerm] at h
    | token l f =>
      simp only [run, runWith, AppTerm.toTerm, Term.satisfy] at h
      cases hw : w[i]? with
      | none => simp [hw] at h
      | some t => cases hf : f t <;> simp [hw, hf, runWith] at h
    | map f p ihp =>
      simp only [run, runWith, AppTerm.toTerm] at h
      split at h
      · simp at h
      · simp at h
      · simp at h
      · next hp => exact ihp hi hp
    | map2 f p q ihp ihq =>
      simp only [run, runWith, AppTerm.toTerm] at h
      split at h
      · simp at h
      · next b m hp =>
        have sp := soundness hi ⟨_, hp⟩
        rcases sp.nullable_or_first hτ with ⟨hn, rfl⟩ | ⟨-, t, hw, h⟩
        · split at h
          · simp at h
          · simp at h
          · simp at h
          · next hq =>
            exact (ihq hi hq).imp (.inr ⟨hn, ·⟩) fun ⟨t, hw, h⟩ => ⟨t, hw, .inr ⟨hn, h⟩⟩
        · exact .inr ⟨t, hw, .inl h⟩
      · simp at h
      · next hp => exact (ihp hi hp).imp .inl fun ⟨t, hw, h⟩ => ⟨t, hw, .inl h⟩
    | orElse p q ihp ihq =>
      simp only [run, runWith, AppTerm.toTerm] at h
      split at h
      · obtain ⟨⟨log', o⟩, hq, heq⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨-, rfl⟩ := Prod.mk.inj heq
        exact (ihq hi hq).imp .inr fun ⟨t, hw, h⟩ => ⟨t, hw, .inr h⟩
      · exact (ihp hi h).imp .inl fun ⟨t, hw, h⟩ => ⟨t, hw, .inl h⟩
    | quiet p ihp =>
      obtain ⟨⟨log', o⟩, hp, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      exact ihp hi hp
    | label l p ihp =>
      obtain ⟨⟨log', o⟩, hp, heq⟩ := Option.map_eq_some_iff.mp h
      obtain rfl : o = .committed := by cases log' <;> exact (Prod.mk.inj heq).2
      exact ihp hi hp
    | rule r =>
      first
      | exact (ih hi h).imp (hτ.aborts _) fun ⟨t, hw, h⟩ => ⟨t, hw, hτ.first _ _ h⟩
      | simp [run, runWith, runRules, AppTerm.toTerm] at h

/-- If a term returns and `Starts` does not contain the next token, it fails recoverably. -/
theorem Returns.recoverable_of_not_starts (hτ : τ.Covers g) {p : AppTerm T N A} {i : Nat}
    {log : Log} {o : Outcome A} (hi : i ≤ w.size) (h : Returns g.toGrammar p.toTerm w i (log, o))
    (hs : ¬ p.Starts τ w[i]?) : o = .recoverable := by
  cases o with
  | recoverable => rfl
  | success a j =>
    exact (hs (((soundness hi h).nullable_or_first hτ).elim (fun h => .inr (.inl h.1))
      (.inl ·.2))).elim
  | committed => exact (hs ((h.aborts_or_first hτ hi).elim (fun h => .inr (.inr h)) .inl)).elim

/-! ## Termination

`Term.Nullable` and `Term.LeftCalls` in `Sectio.Termination` cover terms with `>>=`, and take the
values into account. They imply `Nullable` and `LeftCalls` here, which is enough for termination
without any condition on choices. The converse fails in general: if the table calls a rule nullable
whose result type is empty, there is no value that the rule could return. -/

theorem AppTerm.nullable_of_toTerm {p : AppTerm T N A} {a : A}
    (h : p.toTerm.Nullable (fun r _ => τ.nullable r) a) : p.Nullable τ := by
  induction p with
  | token l f => simp [toTerm, Term.satisfy, Term.Nullable] at h
  | map f p ih => obtain ⟨_, h, -⟩ := h; exact ih h
  | map2 f p q ihp ihq => obtain ⟨_, hp, _, hq, -⟩ := h; exact ⟨ihp hp, ihq hq⟩
  | orElse p q ihp ihq => exact h.imp ihp ihq
  | quiet p ih => exact ih h
  | label l p ih => exact ih h
  | pure | position => trivial
  | _ => exact h

theorem AppTerm.leftCalls_of_toTerm {p : AppTerm T N A} {r : Σ B, N B}
    (h : p.toTerm.LeftCalls (fun r _ => τ.nullable r) r) : p.LeftCalls τ r := by
  induction p with
  | token l f => simp [toTerm, Term.satisfy, Term.LeftCalls, Term.Nullable] at h
  | map f p ih => exact h.elim ih fun ⟨_, _, h⟩ => h.elim
  | map2 f p q ihp ihq =>
    rcases h with h | ⟨_, hp, h | ⟨_, _, h⟩⟩
    · exact .inl (ihp h)
    · exact .inr ⟨nullable_of_toTerm hp, ihq h⟩
    · exact h.elim
  | orElse p q ihp ihq => exact h.imp ihp ihq
  | quiet p ih => exact ih h
  | label l p ih => exact ih h
  | _ => exact h

/-- **Termination without left recursion.** The parser returns on every input. Of the table,
only `nullable` has to cover the grammar, and choices need no condition. -/
theorem NoLeftRecursion.returns (hl : NoLeftRecursion τ g)
    (hτ : ∀ {A} (r : N A), (g A r).Nullable τ → τ.nullable r) (p : AppTerm T N A) (w : Array T)
    {i : Nat} (hi : i ≤ w.size) : ∃ x, Returns g.toGrammar p.toTerm w i x :=
  Grammar.NoLeftRecursion.returns (ν := fun r _ => τ.nullable r)
    (fun r _ h => hτ r (AppTerm.nullable_of_toTerm h))
    (Subrelation.wf (fun h => AppTerm.leftCalls_of_toTerm h) hl) p.toTerm w hi

/-! ## Completeness -/

/-- The results that are followed by a token in `C`. -/
def Needed.next (w : Array T) (C : Next T) : Needed A := fun _ j => C w[j]?

/-- One term, given the rules that it calls: at `i` those that it calls before reading a token,
and after `i` all of them. -/
theorem AppTerm.Choices.lossless (hτ : τ.Covers g) {p : AppTerm T N A} {C : Next T}
    {i : Nat} (h : p.Choices τ C) (hi : i ≤ w.size)
    (now : ∀ r, p.LeftCalls τ r → Lossless g.toGrammar w (.rule r.2) i (.next w (τ.follow r.2)))
    (later : ∀ m, i < m → m ≤ w.size →
      ∀ A (r : N A), Lossless g.toGrammar w (.rule r) m (.next w (τ.follow r))) :
    Lossless g.toGrammar w p.toTerm i (.next w C) := by
  induction p generalizing i C with
  | pure a => exact .pure ..
  | empty => exact .empty ..
  | abort => exact .abort ..
  | expected l => exact .expected ..
  | position => exact .position ..
  | token l f => exact .satisfy ..
  | map f p ih =>
    refine .bind ((ih h hi now later).anti fun a m ⟨b, j, hs, hC⟩ => ?_)
      fun _ _ _ _ => .pure ..
    obtain ⟨-, rfl, -⟩ := Spec.pure_iff.mp hs
    exact hC
  | map2 f p q ihp ihq =>
    refine .bind ((ihp h.1 hi (fun r hr => now r (.inl hr)) later).anti
      fun a m ⟨c, j, hs, hC⟩ => ?_) fun log a m hp => ?_
    · obtain ⟨b, j', hq, hs⟩ := Spec.bind_iff.mp hs
      obtain ⟨-, rfl, -⟩ := Spec.pure_iff.mp hs
      exact hq.predict hτ hC
    · have ⟨him, hm⟩ := hp.bounds hi
      have hq := ihq h.2 hm (fun r hr => ?_) fun k hk => later k (Nat.lt_of_le_of_lt him hk)
      · refine .bind (hq.anti fun b j ⟨c, j', hs, hC⟩ => ?_) fun _ _ _ _ => .pure ..
        obtain ⟨-, rfl, -⟩ := Spec.pure_iff.mp hs
        exact hC
      · -- Either `p` has read a token, or `q` still runs at `i`, and `p` is nullable.
        rcases (soundness hi hp).nullable_or_first hτ with ⟨hn, rfl⟩ | ⟨hlt, -⟩
        · exact now r (.inr ⟨hn, hr⟩)
        · exact later m hlt hm _ r.2
  | orElse p q ihp ihq =>
    have hp := ihp h.1 hi (fun r hr => now r (.inl hr)) later
    refine .orElse_of_disjoint hp (ihq h.2.1 hi (fun r hr => now r (.inr hr)) later) ?_
    by_cases hs : p.Starts τ w[i]?
    · exact .inl fun b k hq hC => h.2.2 _ hs (hq.predict hτ hC)
    · obtain ⟨log, o, hr, -⟩ := hp.decides
      exact .inr ⟨log, hr.recoverable_of_not_starts hτ hi hs ▸ hr⟩
  | quiet p ih => exact .quiet (ih h hi now later)
  | label l p ih => exact .label (ih h hi now later)
  | rule r => exact (now _ rfl).anti fun _ _ hC => h _ hC

/-- All rules, by induction on the rest of the input, and then on the calls before a token. -/
theorem rules_lossless (hτ : τ.Covers g)
    (h : ∀ A (r : N A), (g A r).Choices τ (τ.follow r)) (hl : NoLeftRecursion τ g)
    {i : Nat} (hi : i ≤ w.size) (r : Σ A, N A) :
    Lossless g.toGrammar w (.rule r.2) i (.next w (τ.follow r.2)) := by
  induction hd : w.size - i using Nat.strongRecOn generalizing i r with
  | ind d ih =>
    subst hd
    induction r using hl.induction with
    | _ r ihr =>
      exact .rule ((h _ r.2).lossless hτ hi ihr
        fun m him hm A r => ih (w.size - m) (by omega) hm ⟨A, r⟩ rfl)

/-- **Nothing is lost.** If the grammar satisfies the condition, no choice discards a result that
reads the whole input, whatever the input is. -/
theorem OrderedLL1.lossless {p : AppTerm T N A} (h : OrderedLL1 g p) (w : Array T) :
    Lossless g.toGrammar w p.toTerm 0 (.all w) := by
  obtain ⟨τ, hτ, hp, hr, hl⟩ := h
  refine (hp.lossless hτ (Nat.zero_le _) (fun r _ => rules_lossless hτ hr hl (Nat.zero_le _) r)
    fun m _ hm A r => rules_lossless hτ hr hl hm ⟨A, r⟩).anti fun _ j hj => ?_
  obtain rfl : j = w.size := hj
  exact Array.getElem?_size ..

/-- **Completeness.** If the grammar satisfies the condition, then on every input, running `p` with
`eof` finds exactly the results of `p` that read the whole input. -/
theorem OrderedLL1.complete_iff {p : AppTerm T N A} (h : OrderedLL1 g p) (w : Array T) (a : A) :
    (∃ log j, Returns g.toGrammar p.toTerm.complete w 0 (log, .success a j)) ↔
      Spec g.toGrammar p.toTerm w 0 a w.size :=
  (h.lossless w).complete_iff (Nat.zero_le _) a

/-- **Termination.** The parser returns on every input. This does not depend on the choices. -/
theorem OrderedLL1.returns {p : AppTerm T N A} (h : OrderedLL1 g p) (w : Array T) :
    ∃ x, Returns g.toGrammar p.toTerm w 0 x :=
  let ⟨_, hτ, _, _, hl⟩ := h
  hl.returns hτ.nullable p w (Nat.zero_le _)

/-- At most one value can be read from the whole input. As for `Lossless.unique`, this is about
results, not derivations. -/
theorem OrderedLL1.unique {p : AppTerm T N A} (h : OrderedLL1 g p) {w : Array T} {a b : A}
    (ha : Spec g.toGrammar p.toTerm w 0 a w.size) (hb : Spec g.toGrammar p.toTerm w 0 b w.size) :
    a = b :=
  ((h.lossless w).unique ha rfl hb rfl).1

/-! ## Why each part is needed -/

section Counterexamples

private def noAppRules : AppGrammar T NoRule := fun _ r => nomatch r

private def noTable : Table T NoRule where
  nullable r := nomatch r
  first r := nomatch r
  aborts r := nomatch r
  follow r := nomatch r

private def char (c : Char) : AppTerm Char N Char := .token c.toString (· == c)

/-- An optional `a`, with the sides in the wrong order. -/
private def wrongOption : AppTerm Char NoRule (Option Char) :=
  .orElse (.pure none) (.map some (char 'a'))

private def wrongOrder : AppTerm Char NoRule (Option Char) :=
  .map2 (fun x _ => x) wrongOption (char 'b')

/-- **LL(1) without the order is not sufficient.** The only choice of `(pure none ⊕ 'a') 'b'` is
LL(1): the next token is `b` for the left side and `a` for the right one. But the parser takes the
left side at once, and fails on "ab". -/
theorem ll1_not_sufficient :
    Disjoint noTable (.pure none) (.map some (char 'a')) ((char 'b').Predict noTable (· = none)) ∧
    Spec noAppRules.toGrammar wrongOrder.toTerm #['a', 'b'] 0 (some 'a') 2 ∧
    ∀ log a j, ¬ Returns noAppRules.toGrammar wrongOrder.toTerm #['a', 'b'] 0
      (log, .success a j) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Disjoint, AppTerm.Predict, AppTerm.First, AppTerm.Nullable, char]
  · refine Spec.bind_iff.mpr ⟨some 'a', 1, Spec.orElse_iff.mpr (.inr (Spec.bind_iff.mpr
      ⟨'a', 1, Spec.satisfy_iff.mpr ⟨rfl, rfl, rfl⟩, Spec.pure_iff.mpr ⟨rfl, rfl, by simp⟩⟩)),
      Spec.bind_iff.mpr
        ⟨'b', 2, Spec.satisfy_iff.mpr ⟨rfl, rfl, rfl⟩, Spec.pure_iff.mpr ⟨rfl, rfl, by simp⟩⟩⟩
  · rintro log a j ⟨n, h⟩
    simp [run, runWith, wrongOrder, wrongOption, char, AppTerm.toTerm, Term.satisfy] at h

/-- `loop = loop`, and an endless chain `chain 0 = chain 1`, `chain 1 = chain 2`, and so on. -/
private inductive LoopRule : Type → Type
  | loop : LoopRule Unit
  | chain (n : Nat) : LoopRule Unit

private def loopGrammar : AppGrammar Char LoopRule
  | _, .loop => .rule .loop
  | _, .chain n => .rule (.chain (n + 1))

/-- The grammar has no choices, so everything but `NoLeftRecursion` holds. -/
example : ∃ τ : Table Char LoopRule, τ.Covers loopGrammar ∧
    (∀ n, (AppTerm.rule (.chain n)).Choices τ (· = none)) ∧
    (AppTerm.rule .loop).Choices τ (· = none) ∧
    ∀ A (r : LoopRule A), (loopGrammar A r).Choices τ (τ.follow r) := by
  refine ⟨⟨fun _ => False, fun _ _ => False, fun _ => False, fun _ _ => True⟩,
    ⟨fun r => ?_, fun r _ => ?_, fun r => ?_⟩, fun _ _ _ => trivial, fun _ _ => trivial,
    fun _ r => ?_⟩
  · cases r <;> exact id
  · cases r <;> exact id
  · cases r <;> exact id
  · cases r <;> exact fun _ _ => trivial

private theorem loopRules_none (n : Nat) (w : Array Char) (i : Nat) :
    runRules loopGrammar.toGrammar n _ .loop w i = none ∧
      ∀ k, runRules loopGrammar.toGrammar n _ (.chain k) w i = none := by
  induction n with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n ih => exact ⟨ih.1, fun k => ih.2 (k + 1)⟩

/-- **Left recursion.** `loop` calls itself, and never returns. -/
example (w : Array Char) (x) : ¬ Returns loopGrammar.toGrammar (.rule .loop) w 0 x :=
  fun ⟨n, h⟩ => by simp [run, runWith, loopRules_none] at h

/-- **Infinitely many rules.** No rule of the chain calls itself, not even indirectly, but the
parser never returns. -/
example (w : Array Char) (x) : ¬ Returns loopGrammar.toGrammar (.rule (.chain 0)) w 0 x :=
  fun ⟨n, h⟩ => by simp [run, runWith, loopRules_none] at h

/-- **The condition is not necessary.** Both sides of `'a' ⊕ 'a'` start with the same token, but
the right side has no other results than the left one. -/
theorem orderedLL1_not_necessary :
    ∃ p : AppTerm Char NoRule Char, ¬ OrderedLL1 noAppRules p ∧
      ∀ w, Lossless noAppRules.toGrammar w p.toTerm 0 (.all w) := by
  refine ⟨.orElse (char 'a') (char 'a'), fun ⟨τ, _, h, _⟩ => ?_, fun w => ?_⟩
  · exact h.2.2 (some 'a') (.inl ⟨_, rfl, rfl⟩) (.inl ⟨_, rfl, rfl⟩)
  · refine .orElse (.satisfy ..) (fun _ _ _ _ _ _ h _ => h) (fun _ _ => .satisfy ..)
      fun _ ⟨n, h⟩ => ?_
    simp only [run, runWith, char, AppTerm.toTerm, Term.satisfy] at h
    cases hw : w[0]? with
    | none => simp [hw] at h
    | some t => cases ht : t == 'a' <;> simp [hw, ht, runWith] at h

end Counterexamples

/-! ## Example: nested arrays

`value = digit ⊕ '[' items must(']')`, `items = value rest ⊕ pure []` and
`rest = (',' must(value)) rest ⊕ pure []`. So `items` is `sepBy value ','`. -/

section Example

private inductive Value where
  | digit (c : Char)
  | array (items : List Value)

private inductive ArrayRule : Type → Type
  | value : ArrayRule Value
  | items : ArrayRule (List Value)
  | rest : ArrayRule (List Value)

private def arrayGrammar : AppGrammar Char ArrayRule
  | _, .value =>
    .orElse (.map .digit (.token "digit" Char.isDigit))
      (.map2 (fun _ vs => .array vs) (char '[')
        (.map2 (fun vs _ => vs) (.rule .items) (.must (char ']'))))
  | _, .items => .orElse (.map2 List.cons (.rule .value) (.rule .rest)) (.pure [])
  | _, .rest => .manyBody (.map2 (fun _ v => v) (char ',') (.must (.rule .value))) (.rule .rest)

private def arrayTable : Table Char ArrayRule where
  nullable | .value => False | .items => True | .rest => True
  first
    | .value, c => c.isDigit ∨ c = '['
    | .items, c => c.isDigit ∨ c = '['
    | .rest, c => c = ','
  aborts _ := False
  follow
    | .value, o => o = some ',' ∨ o = some ']' ∨ o = none
    | .items, o => o = some ']'
    | .rest, o => o = some ']'

private theorem array_orderedLL1 : OrderedLL1 arrayGrammar (.rule .value) := by
  refine ⟨arrayTable, ⟨fun r => ?_, fun r t => ?_, fun r => ?_⟩, ?_, fun _ r => ?_,
    .of_rank (fun | .value => 0 | .items => 1 | .rest => 0) fun r r' => ?_⟩
  · cases r <;> simp [arrayGrammar, arrayTable, AppTerm.manyBody, AppTerm.must, AppTerm.Nullable,
      char]
  · cases r <;> simp [arrayGrammar, arrayTable, AppTerm.manyBody, AppTerm.must, AppTerm.Nullable,
      AppTerm.First, char]
  · cases r <;> simp [arrayGrammar, arrayTable, AppTerm.manyBody, AppTerm.must, AppTerm.Nullable,
      AppTerm.Aborts, char]
  · simp [arrayTable, AppTerm.Choices]
  · cases r <;> simp [arrayGrammar, arrayTable, AppTerm.manyBody, AppTerm.must, AppTerm.Nullable,
      AppTerm.First, AppTerm.Aborts, AppTerm.Predict, AppTerm.Starts, AppTerm.Choices, Ordered,
      char]
    · rintro _ c rfl hc h
      simp [Option.some.inj h] at hc
    · rintro _ c rfl hc h
      simp [Option.some.inj h] at hc
  · cases r <;> simp [arrayGrammar, arrayTable, AppTerm.manyBody, AppTerm.must, AppTerm.Nullable,
      AppTerm.LeftCalls, char]
    rintro rfl
    rfl

/-- On every input, the parser of nested arrays finds every way to read the whole input. -/
theorem arrays_complete (w : Array Char) (a : Value) :
    (∃ log j, Returns arrayGrammar.toGrammar (.complete (.rule .value)) w 0 (log, .success a j)) ↔
      Spec arrayGrammar.toGrammar (.rule .value) w 0 a w.size :=
  array_orderedLL1.complete_iff w a

private def readsAll (s : String) : Bool :=
  match run arrayGrammar.toGrammar 20 (.complete (.rule .value)) s.toList.toArray 0 with
  | some (_, .success _ _) => true
  | _ => false

#guard readsAll "[1,[2,3],[]]"
#guard !readsAll "[1,]"

end Example

end Sectio
