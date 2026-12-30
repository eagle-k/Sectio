import Sectio.Laws

/-!
# Laws of the relations

`Sectio.Laws` is about terms as parsers. Here the same equations are read as equations between
relations (`p ≃ᵣ q`), and the two readings differ in both directions:

- The laws that let the left side of a choice win, `pure a ⊕ p = pure a` and `must p ⊕ q = must p`,
  fail for relations, where choice is union.
- The three equations that fail for parsers hold for relations.

All other laws hold in both readings.
-/

namespace Sectio

variable {T : Type} {N : Type → Type} {A B C : Type}

/-! ## Equality of relations -/

/-- `σ` only relates positions inside the input, and never goes backwards.
Every grammar satisfies this (`specRules_bounds`). -/
def InBounds (σ : ∀ A, N A → Rel T A) : Prop :=
  ∀ A (r : N A) w i a j, σ A r w i a j → i ≤ j ∧ j ≤ w.size

/-- `p` and `q` have the same relation, whatever relations `σ` the rule names stand for,
as long as these stay inside the input. -/
def SpecEquiv (p q : Term T N A) : Prop :=
  ∀ σ : ∀ A, N A → Rel T A, InBounds σ → ∀ w i a j, specWith σ p w i a j ↔ specWith σ q w i a j

@[inherit_doc] scoped infix:50 " ≃ᵣ " => SpecEquiv

namespace SpecEquiv

theorem refl (p : Term T N A) : p ≃ᵣ p := fun _ _ _ _ _ _ => .rfl

theorem symm {p q : Term T N A} (h : p ≃ᵣ q) : q ≃ᵣ p :=
  fun σ hσ w i a j => (h σ hσ w i a j).symm

theorem trans {p q r : Term T N A} (h₁ : p ≃ᵣ q) (h₂ : q ≃ᵣ r) : p ≃ᵣ r :=
  fun σ hσ w i a j => (h₁ σ hσ w i a j).trans (h₂ σ hσ w i a j)

/-! Equal terms can be exchanged inside every form of terms. -/

theorem bind {p p' : Term T N A} {k k' : A → Term T N B}
    (hp : p ≃ᵣ p') (hk : ∀ a, k a ≃ᵣ k' a) : .bind p k ≃ᵣ .bind p' k' := fun σ hσ w i a j => by
  simp only [specWith, hp σ hσ, hk _ σ hσ]

theorem orElse {p p' q q' : Term T N A} (hp : p ≃ᵣ p') (hq : q ≃ᵣ q') :
    .orElse p q ≃ᵣ .orElse p' q' := fun σ hσ w i a j => by
  simp only [specWith, hp σ hσ, hq σ hσ]

theorem quiet {p q : Term T N A} (h : p ≃ᵣ q) : .quiet p ≃ᵣ .quiet q := h

theorem label (l : Label) {p q : Term T N A} (h : p ≃ᵣ q) : .label l p ≃ᵣ .label l q := h

/-- Exchanging equal terms, also in every rule of the grammar, does not change the relation. -/
theorem spec_iff {g g' : Grammar T N} (hg : ∀ A (r : N A), g A r ≃ᵣ g' A r)
    {p q : Term T N A} (h : p ≃ᵣ q) (w : Array T) (i : Nat) (a : A) (j : Nat) :
    Spec g p w i a j ↔ Spec g' q w i a j := by
  have hr (n : Nat) : specRules g n = specRules g' n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext A r w i a j
      simp only [specRules, ← ih]
      exact propext (hg A r _ (specRules_bounds g n) w i a j)
  exact exists_congr fun n => hr n ▸ h _ (specRules_bounds g n) w i a j

end SpecEquiv

/-- **Rewriting is sound.** Replace terms by ones that are equal as parsers, also in the rules.
Every success after that is still allowed by the relation of the original term,
even if the two relations differ. -/
theorem Equiv.soundness {g g' : Grammar T N} (hg : ∀ A (r : N A), g A r ≃ g' A r)
    {p q : Term T N A} (h : p ≃ q) {w : Array T} {i j : Nat} {log : Log} {a : A}
    (hi : i ≤ w.size) (hq : Returns g' q w i (log, .success a j)) : Spec g p w i a j :=
  Sectio.soundness hi ((Equiv.returns_iff hg h ..).mpr hq)

namespace SpecLaws

open Term

/-! ## Sequencing is a monad -/

theorem pure_bind (a : A) (k : A → Term T N B) : .bind (.pure a) k ≃ᵣ k a := by
  intro σ hσ w i b j
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl, _⟩, h⟩; exact h
  · intro h
    have hb := specWith_bounds hσ h
    exact ⟨a, i, ⟨rfl, rfl, Nat.le_trans hb.1 hb.2⟩, h⟩

theorem bind_pure (p : Term T N A) : .bind p .pure ≃ᵣ p := by
  intro σ hσ w i a j
  constructor
  · rintro ⟨_, _, h, rfl, rfl, _⟩; exact h
  · intro h; exact ⟨a, j, h, rfl, rfl, (specWith_bounds hσ h).2⟩

theorem bind_assoc (p : Term T N A) (k : A → Term T N B) (h : B → Term T N C) :
    .bind (.bind p k) h ≃ᵣ .bind p fun a => .bind (k a) h := by
  intro σ _ w i c j
  constructor
  · rintro ⟨b, m, ⟨a, l, hp, hk⟩, hh⟩; exact ⟨a, l, hp, b, m, hk, hh⟩
  · rintro ⟨a, l, hp, b, m, hk, hh⟩; exact ⟨b, m, ⟨a, l, hp, hk⟩, hh⟩

/-! ## Choice is union -/

theorem orElse_assoc (p q r : Term T N A) :
    .orElse (.orElse p q) r ≃ᵣ .orElse p (.orElse q r) := fun _ _ _ _ _ _ => or_assoc

theorem empty_orElse (p : Term T N A) : .orElse .empty p ≃ᵣ p :=
  fun _ _ _ _ _ _ => by simp [specWith]

theorem orElse_empty (p : Term T N A) : .orElse p .empty ≃ᵣ p :=
  fun _ _ _ _ _ _ => by simp [specWith]

theorem orElse_self (p : Term T N A) : .orElse p p ≃ᵣ p := fun _ _ _ _ _ _ => or_self_iff

theorem bind_orElse (p : Term T N A) (k h : A → Term T N B) :
    (.bind p fun a => .orElse (k a) (h a)) ≃ᵣ .orElse (.bind p k) (.bind p h) :=
  fun _ _ _ _ _ _ => by simp only [specWith, and_or_left, exists_or]

/-! ## `must` does nothing -/

theorem must_eq (p : Term T N A) : must p ≃ᵣ p := fun _ _ _ _ _ _ => by simp [must, specWith]

theorem must_must (p : Term T N A) : must (must p) ≃ᵣ must p := must_eq _

theorem must_orElse (p q : Term T N A) : must (.orElse p q) ≃ᵣ .orElse p (must q) :=
  orElse_assoc p q .abort

theorem must_bind (p : Term T N A) (k : A → Term T N B) :
    must (.bind p k) ≃ᵣ .bind (must p) fun a => must (k a) :=
  (must_eq _).trans (.symm (.bind (must_eq p) fun a => must_eq (k a)))

/-! ## `quiet`, `label` and `opaque` do nothing -/

theorem quiet_eq (p : Term T N A) : .quiet p ≃ᵣ p := .refl p

theorem label_eq (l : Label) (p : Term T N A) : .label l p ≃ᵣ p := .refl p

theorem opaque_eq (l : Label) (p : Term T N A) : «opaque» l p ≃ᵣ p :=
  fun _ _ _ _ _ _ => by simp [«opaque», specWith]

theorem quiet_orElse (p q : Term T N A) :
    .quiet (.orElse p q) ≃ᵣ .orElse (.quiet p) (.quiet q) := .refl (.orElse p q)

theorem quiet_bind (p : Term T N A) (k : A → Term T N B) :
    .quiet (.bind p k) ≃ᵣ .bind (.quiet p) fun a => .quiet (k a) := .refl (.bind p k)

theorem quiet_quiet (p : Term T N A) : .quiet (.quiet p) ≃ᵣ .quiet p := .refl p

theorem label_orElse (l : Label) (p q : Term T N A) :
    .label l (.orElse p q) ≃ᵣ .orElse (.label l p) (.label l q) := .refl (.orElse p q)

theorem label_must (l : Label) (p : Term T N A) : .label l (must p) ≃ᵣ must (.label l p) :=
  .refl (must p)

theorem label_label (l m : Label) (p : Term T N A) : .label l (.label m p) ≃ᵣ .label l p :=
  .refl p

theorem label_expected (l m : Label) : .label l (.expected m) ≃ᵣ (.expected l : Term T N A) :=
  .refl .empty

theorem label_empty (l : Label) : .label l .empty ≃ᵣ (.empty : Term T N A) := .refl .empty

theorem label_abort (l : Label) : .label l .abort ≃ᵣ (.abort : Term T N A) := .refl .abort

theorem quiet_label (l : Label) (p : Term T N A) : .quiet (.label l p) ≃ᵣ .quiet p := .refl p

theorem label_quiet (l : Label) (p : Term T N A) : .label l (.quiet p) ≃ᵣ .quiet p := .refl p

theorem opaque_orElse (l : Label) (p q : Term T N A) :
    «opaque» l (.orElse p q) ≃ᵣ .orElse («opaque» l p) («opaque» l q) :=
  (opaque_eq l _).trans (.symm (.orElse (opaque_eq l p) (opaque_eq l q)))

theorem opaque_must (l : Label) (p : Term T N A) :
    «opaque» l (must p) ≃ᵣ must («opaque» l p) :=
  (opaque_eq l _).trans ((must_eq p).trans (.symm ((must_eq _).trans (opaque_eq l p))))

/-! ## `count` -/

theorem count_congr (n : Nat) {p q : Term T N A} (h : p ≃ᵣ q) : count n p ≃ᵣ count n q := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .bind h fun _ => .bind ih fun _ => .refl _

theorem count_zero (p : Term T N A) : count 0 p ≃ᵣ .pure [] := .refl _

theorem count_one (p : Term T N A) : count 1 p ≃ᵣ .bind p fun x => .pure [x] :=
  .bind (.refl p) fun _ => pure_bind _ _

theorem count_add (m n : Nat) (p : Term T N A) :
    count (m + n) p ≃ᵣ
      .bind (count m p) fun xs => .bind (count n p) fun ys => .pure (xs ++ ys) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact .symm ((pure_bind _ _).trans (bind_pure _))
  | succ m ih =>
    rw [Nat.succ_add]
    refine .trans (.bind (.refl p) fun x => ?_) (.symm (bind_assoc _ _ _))
    refine .trans (.bind ih fun _ => .refl _) (.trans (bind_assoc _ _ _) (.symm ?_))
    refine .trans (bind_assoc _ _ _) (.bind (.refl _) fun xs => ?_)
    refine .trans (pure_bind _ _) (.symm ?_)
    exact .trans (bind_assoc _ _ _) (.bind (.refl _) fun ys => pure_bind _ _)

theorem must_count (n : Nat) (p : Term T N A) : must (count n p) ≃ᵣ count n (must p) :=
  (must_eq _).trans (.symm (count_congr n (must_eq p)))

theorem quiet_count (n : Nat) (p : Term T N A) : .quiet (count n p) ≃ᵣ count n (.quiet p) :=
  (quiet_eq _).trans (.symm (count_congr n (quiet_eq p)))

/-! ## Equations that hold only for relations

The parser fails these: see `Laws.not_orElse_comm`, `Laws.not_bind_empty`
and `Laws.not_orElse_bind`. -/

theorem orElse_comm (p q : Term T N A) : .orElse p q ≃ᵣ .orElse q p := fun _ _ _ _ _ _ => or_comm

theorem bind_empty (p : Term T N A) : (.bind p fun _ => .empty) ≃ᵣ (.empty : Term T N B) :=
  fun _ _ _ _ _ _ => by simp [specWith]

theorem orElse_bind (p q : Term T N A) (k : A → Term T N B) :
    .bind (.orElse p q) k ≃ᵣ .orElse (.bind p k) (.bind q k) :=
  fun _ _ _ _ _ _ => by simp only [specWith, or_and_right, exists_or]

/-- With `must`, both the parser and the relation satisfy right distributivity. -/
theorem orElse_bind_must (p q : Term T N A) (k : A → Term T N B) :
    (.bind (.orElse p q) fun a => must (k a)) ≃ᵣ
      .orElse (.bind p fun a => must (k a)) (.bind q fun a => must (k a)) :=
  orElse_bind p q _

/-! ## Equations that hold only for parsers

The relation keeps the results of the right side: see `Laws.pure_orElse`
and `Laws.must_orElse_left`. -/

theorem not_pure_orElse :
    ¬ ∀ (a : Nat) (p : Term Char NoRule Nat), .orElse (.pure a) p ≃ᵣ .pure a := fun h => by
  have := h 0 (.pure 1) (fun _ r => nomatch r) (fun _ r => nomatch r) #[] 0 1 0
  simp [specWith] at this

theorem not_must_orElse_left :
    ¬ ∀ p q : Term Char NoRule Nat, .orElse (must p) q ≃ᵣ must p := fun h => by
  have := h (.pure 0) (.pure 1) (fun _ r => nomatch r) (fun _ r => nomatch r) #[] 0 1 0
  simp [must, specWith] at this

end SpecLaws

end Sectio
