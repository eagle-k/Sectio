import Sectio.Soundness

/-!
# Erasure of commits

Committing only cuts alternatives off. `uncommit` turns every `abort` into `empty`,
in a term and in all rules of a grammar, so that `must p` becomes `p ⊕ empty`.
The theorem says that this changes nothing unless the parser commits:
every other result stays the same, including its log.

If the parser commits, we only prove that it no longer does after the erasure
(`uncommit_never_commits`): it may succeed, fail recoverably, or diverge.
-/

namespace Sectio

variable {T : Type} {N : Type → Type} {A : Type}

/-- Turns every `abort` into `empty`. Rule names are kept: see `Grammar.uncommit`. -/
def Term.uncommit {A : Type} : Term T N A → Term T N A
  | .pure a => .pure a
  | .empty => .empty
  | .abort => .empty
  | .expected l => .expected l
  | .item => .item
  | .position => .position
  | .bind p k => .bind p.uncommit fun a => (k a).uncommit
  | .orElse p q => .orElse p.uncommit q.uncommit
  | .quiet p => .quiet p.uncommit
  | .label l p => .label l p.uncommit
  | .rule r => .rule r

/-- Turns every `abort` in the rules into `empty`. -/
def Grammar.uncommit (g : Grammar T N) : Grammar T N := fun _ r => (g _ r).uncommit

/-- If commits can be erased from the rule names, they can be erased from every term. -/
theorem runWith_uncommit {ρ π : ∀ A, N A → Parser T A}
    (hρπ : ∀ A (r : N A) w i log o, o ≠ .committed →
      ρ A r w i = some (log, o) → π A r w i = some (log, o))
    {t : Term T N A} {w : Array T} {i : Nat} {log : Log} {o : Outcome A}
    (ho : o ≠ .committed) (h : runWith ρ t w i = some (log, o)) :
    runWith π t.uncommit w i = some (log, o) := by
  induction t generalizing i log with
  | pure a => exact h
  | empty => exact h
  | abort =>
    simp only [runWith, Option.some.injEq, Prod.mk.injEq] at h
    exact absurd h.2.symm ho
  | expected l => exact h
  | item => exact h
  | position => exact h
  | bind p k ihp ihk =>
    simp only [runWith, Term.uncommit] at h ⊢
    split at h
    · simp at h
    · next hp =>
      obtain ⟨⟨log₂, o₂⟩, hk, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp [ihp (by simp) hp, ihk _ ho hk]
    · next hp => simpa [ihp (by simp) hp] using h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact absurd h.2.symm ho
  | orElse p q ihp ihq =>
    simp only [runWith, Term.uncommit] at h ⊢
    split at h
    · next hp =>
      obtain ⟨⟨log₂, o₂⟩, hq, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp [ihp (by simp) hp, ihq ho hq]
    · next hne =>
      rw [ihp ho h]
      split
      · next heq => exact absurd (h.trans heq) (hne _)
      · rfl
  | quiet p ih =>
    obtain ⟨⟨log₁, o₁⟩, hp, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp [runWith, Term.uncommit, ih ho hp]
  | label l p ih =>
    obtain ⟨⟨log₁, o₁⟩, hp, heq⟩ := Option.map_eq_some_iff.mp h
    cases log₁ <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp [runWith, Term.uncommit, ih ho hp])
  | rule r => exact hρπ _ r _ _ _ _ ho h

theorem runRules_uncommit (g : Grammar T N) (n : Nat) :
    ∀ A (r : N A) w i log o, o ≠ .committed →
      runRules g n A r w i = some (log, o) → runRules g.uncommit n A r w i = some (log, o) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; simp [runRules] at h
  | succ n ih => intro _ _ _ _ _ _ ho h; exact runWith_uncommit ih ho h

/-- **Erasure of commits.** Unless the outcome is a committed failure,
the result stays the same when all commits are erased from the term and the grammar. -/
theorem Returns.uncommit {g : Grammar T N} {t : Term T N A} {w : Array T} {i : Nat}
    {log : Log} {o : Outcome A} (ho : o ≠ .committed) (h : Returns g t w i (log, o)) :
    Returns g.uncommit t.uncommit w i (log, o) :=
  let ⟨n, h⟩ := h
  ⟨n, runWith_uncommit (runRules_uncommit g n) ho h⟩

/-- The assumption is necessary: `must empty ⊕ pure ()` commits, but succeeds without the commit. -/
example :
    let t : Term Char NoRule Unit := .orElse (.must .empty) (.pure ())
    Returns noRules t #[] 0 (none, .committed) ∧
      Returns noRules.uncommit t.uncommit #[] 0 (none, .success () 0) :=
  ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩

/-- After erasing the commits, no term commits. -/
theorem runWith_uncommit_ne_committed {ρ : ∀ A, N A → Parser T A}
    (hρ : ∀ A (r : N A) w i log, ρ A r w i ≠ some (log, .committed))
    (t : Term T N A) (w : Array T) (i : Nat) (log : Log) :
    runWith ρ t.uncommit w i ≠ some (log, .committed) := by
  intro h
  induction t generalizing i log with
  | pure a => simp [runWith, Term.uncommit] at h
  | empty => simp [runWith, Term.uncommit] at h
  | abort => simp [runWith, Term.uncommit] at h
  | expected l => simp [runWith, Term.uncommit] at h
  | item => simp only [runWith, Term.uncommit] at h; split at h <;> simp at h
  | position => simp [runWith, Term.uncommit] at h
  | bind p k ihp ihk =>
    simp only [runWith, Term.uncommit] at h
    split at h
    · simp at h
    · obtain ⟨⟨log₂, o₂⟩, hk, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      exact ihk _ _ _ hk
    · simp at h
    · next hp => exact ihp _ _ hp
  | orElse p q ihp ihq =>
    simp only [runWith, Term.uncommit] at h
    split at h
    · obtain ⟨⟨log₂, o₂⟩, hq, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      exact ihq _ _ hq
    · exact ihp _ _ h
  | quiet p ih =>
    obtain ⟨⟨log₁, o₁⟩, hp, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj heq
    exact ih _ _ hp
  | label l p ih =>
    obtain ⟨⟨log₁, o₁⟩, hp, heq⟩ := Option.map_eq_some_iff.mp h
    cases log₁ <;> (obtain ⟨-, rfl⟩ := Prod.mk.inj heq; exact ih _ _ hp)
  | rule r => exact hρ _ r _ _ _ h

/-- `uncommit` leaves no commits behind. -/
theorem uncommit_never_commits (g : Grammar T N) (t : Term T N A) (w : Array T) (i : Nat)
    (log : Log) : ¬ Returns g.uncommit t.uncommit w i (log, .committed) := by
  rintro ⟨n, h⟩
  refine runWith_uncommit_ne_committed ?_ t w i log h
  clear h
  induction n with
  | zero => intro _ _ _ _ _ h; simp [runRules] at h
  | succ n ih => intro _ r _ _ _; exact runWith_uncommit_ne_committed ih (g _ r) _ _ _

end Sectio
