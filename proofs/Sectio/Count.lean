import Sectio.Completeness
import Sectio.Laws
import Sectio.Separated

/-!
# Exact repetition

`count n p` runs `p` exactly `n` times. Its laws are in `Sectio.Laws` and `Sectio.SpecLaws`.

Because `n` is fixed, `p` may succeed without consuming input, unlike in `many`.
The F# implementation is a loop, and `countLoop_eq` shows that a model of it
is equal to the recursive definition `Term.count`.
-/

namespace Sectio

open Term

variable {T : Type} {N : Type → Type} {A : Type} {g : Grammar T N} {w : Array T}

/-! ## Termination -/

/-- **Termination of `count`.** It is enough that `p` returns at every position from `i` on.
This is not necessary, because `count` may never reach some of them (see the examples). -/
theorem count_terminates {p : Term T N A} (n : Nat) {i : Nat} (hi : i ≤ w.size)
    (hp : ∀ k, i ≤ k → k ≤ w.size → ∃ x, Returns g p w k x) :
    ∃ x, Returns g (count n p) w i x := by
  induction n generalizing i with
  | zero => exact ⟨_, 0, rfl⟩
  | succ n ih =>
    refine Returns.exists_bind (hp i (Nat.le_refl i) hi) fun _ _ j hj => ?_
    have ⟨hij, hj⟩ := hj.bounds hi
    exact Returns.exists_bind (ih hj fun k hk => hp k (Nat.le_trans hij hk)) fun _ _ _ _ =>
      ⟨_, 0, rfl⟩

/-! ## Results -/

theorem Spec.count_zero_iff {p : Term T N A} {i j : Nat} {xs : List A} :
    Spec g (count 0 p) w i xs j ↔ xs = [] ∧ j = i ∧ i ≤ w.size := Spec.pure_iff

theorem Spec.count_succ_iff {p : Term T N A} {n i j : Nat} {xs : List A} :
    Spec g (count (n + 1) p) w i xs j ↔
      ∃ x ys m, xs = x :: ys ∧ Spec g p w i x m ∧ Spec g (count n p) w m ys j := by
  simp only [count, someOf, Spec.bind_iff, Spec.pure_iff]
  constructor
  · rintro ⟨x, m, hx, ys, _, hys, rfl, rfl, -⟩; exact ⟨x, ys, m, rfl, hx, hys⟩
  · rintro ⟨x, ys, m, rfl, hx, hys⟩; exact ⟨x, m, hx, ys, j, hys, rfl, rfl, hys.bounds.2⟩

/-- `count n p` has exactly `n` results. By soundness, this also holds for the parser. -/
theorem Spec.count_length {p : Term T N A} {n i j : Nat} {xs : List A}
    (h : Spec g (count n p) w i xs j) : xs.length = n := by
  induction n generalizing i xs with
  | zero => obtain ⟨rfl, -⟩ := Spec.count_zero_iff.mp h; rfl
  | succ n ih =>
    obtain ⟨x, ys, m, rfl, -, h⟩ := Spec.count_succ_iff.mp h
    simp [ih h]

/-! ## The loop -/

/-- A model of the loop of `Parser.count` in F#. It keeps the results so far in reverse. -/
def countLoop (p : Parser T A) (w : Array T) :
    Nat → List A → Log → Nat → Option (Log × Outcome (List A))
  | 0, acc, log, i => some (log, .success acc.reverse i)
  | n + 1, acc, log, i =>
    match p w i with
    | none => none
    | some (log', .success a j) => countLoop p w n (a :: acc) (log.join log') j
    | some (log', .recoverable) => some (log.join log', .recoverable)
    | some (log', .committed) => some (log.join log', .committed)

/-- **The loop is equal to the recursive definition**, including logs and divergence. -/
theorem countLoop_eq (ρ : ∀ A, N A → Parser T A) (p : Term T N A) (n i : Nat) :
    countLoop (runWith ρ p) w n [] none i = runWith ρ (count n p) w i := by
  suffices h : ∀ acc log, countLoop (runWith ρ p) w n acc log i =
      (runWith ρ (count n p) w i).map fun (log', o) =>
        (log.join log', match o with
          | .success xs j => .success (acc.reverse ++ xs) j
          | .recoverable => .recoverable
          | .committed => .committed) by
    rw [h]
    rcases runWith ρ (count n p) w i with _ | ⟨_, _ | _ | _⟩ <;> simp
  induction n generalizing i with
  | zero => intro acc log; simp [countLoop, count, runWith]
  | succ n ih =>
    intro acc log
    simp only [countLoop, count, someOf, runWith]
    rcases runWith ρ p w i with _ | ⟨_, ⟨a, j⟩ | _ | _⟩ <;> simp [ih]
    rcases runWith ρ (count n p) w j with _ | ⟨_, _ | _ | _⟩ <;> simp [Log.join_assoc]

/-! ## Examples -/

section Examples

private inductive Rule : Type → Type
  | loop : Rule Char

private def loops : Grammar Char Rule
  | _, .loop => .rule .loop

/-- `p` may succeed without consuming input. `many (pure ())` diverges instead. -/
example (n : Nat) (w : Array Char) : ∃ x, Returns noRules (count n (.pure ())) w 0 x :=
  count_terminates n (Nat.zero_le _) fun _ _ _ => ⟨_, 0, rfl⟩

/-- The condition of `count_terminates` is not necessary: `count 0 p` returns even if `p`
diverges everywhere. -/
example (w : Array Char) : (∀ i x, ¬ Returns loops (.rule .loop) w i x) ∧
    ∃ x, Returns loops (count 0 (.rule .loop)) w 0 x := by
  refine ⟨?_, _, 0, rfl⟩
  rintro i x ⟨n, h⟩
  induction n with
  | zero => simp [run, runWith, runRules] at h
  | succ n ih => exact ih h

end Examples

end Sectio
