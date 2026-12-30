import Sectio.Soundness

/-!
# Erasure of logs

Logs only explain failures. `judge` is the parser with the logs left out,
and the theorem says that it returns exactly the outcomes of `run`.
So neither the outcome nor divergence depends on logs.
-/

namespace Sectio

variable {T : Type} {N : Type → Type} {A : Type}

/-- A parser without logs. `none` means that it has not returned. -/
abbrev Judge (T A : Type) := Array T → Nat → Option (Outcome A)

/-- `runWith` without logs. -/
def judgeWith (ρ : ∀ A, N A → Judge T A) {A : Type} (t : Term T N A) : Judge T A :=
  fun w i =>
    match t with
    | .pure a => some (.success a i)
    | .empty => some .recoverable
    | .abort => some .committed
    | .expected _ => some .recoverable
    | .item =>
      match w[i]? with
      | some a => some (.success a (i + 1))
      | none => some .recoverable
    | .position => some (.success i i)
    | .bind p k =>
      match judgeWith ρ p w i with
      | none => none
      | some (.success a j) => judgeWith ρ (k a) w j
      | some .recoverable => some .recoverable
      | some .committed => some .committed
    | .orElse p q =>
      match judgeWith ρ p w i with
      | some .recoverable => judgeWith ρ q w i
      | other => other
    | .quiet p => judgeWith ρ p w i
    | .label _ p => judgeWith ρ p w i
    | .rule r => ρ _ r w i

/-- `runRules` without logs. -/
def judgeRules (g : Grammar T N) : Nat → ∀ A, N A → Judge T A
  | 0 => fun _ _ _ _ => none
  | n + 1 => fun _ r => judgeWith (judgeRules g n) (g _ r)

/-- `run` without logs. -/
def judge (g : Grammar T N) (n : Nat) (t : Term T N A) : Judge T A :=
  judgeWith (judgeRules g n) t

/-- If the logs can be erased from the rule names, they can be erased from every term. -/
theorem judgeWith_eq {ρ : ∀ A, N A → Parser T A} {π : ∀ A, N A → Judge T A}
    (hρπ : ∀ A (r : N A) w i, π A r w i = (ρ A r w i).map Prod.snd)
    (t : Term T N A) (w : Array T) (i : Nat) :
    judgeWith π t w i = (runWith ρ t w i).map Prod.snd := by
  induction t generalizing i with
  | pure a => rfl
  | empty => rfl
  | abort => rfl
  | expected l => rfl
  | item => simp only [judgeWith, runWith]; cases w[i]? <;> rfl
  | position => rfl
  | bind p k ihp ihk =>
    simp only [judgeWith, runWith, ihp]
    rcases runWith ρ p w i with _ | ⟨log, _ | _ | _⟩ <;> simp [ihk, Function.comp_def]
  | orElse p q ihp ihq =>
    simp only [judgeWith, runWith, ihp]
    rcases runWith ρ p w i with _ | ⟨log, _ | _ | _⟩ <;> simp [ihq, Function.comp_def]
  | quiet p ih => simp [judgeWith, runWith, ih, Function.comp_def]
  | label l p ih =>
    simp only [judgeWith, runWith, ih]
    rcases runWith ρ p w i with _ | ⟨_ | _, _⟩ <;> rfl
  | rule r => exact hρπ _ r w i

theorem judgeRules_eq (g : Grammar T N) (n : Nat) :
    ∀ A (r : N A) w i, judgeRules g n A r w i = (runRules g n A r w i).map Prod.snd := by
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih => intro _ r _ _; exact judgeWith_eq ih (g _ r) _ _

/-- **Erasure of logs.** After the same number of unfoldings, `judge` gives the outcome of `run`,
and has not returned if `run` has not. -/
theorem judge_eq (g : Grammar T N) (n : Nat) (t : Term T N A) (w : Array T) (i : Nat) :
    judge g n t w i = (run g n t w i).map Prod.snd :=
  judgeWith_eq (judgeRules_eq g n) t w i

/-- `t` returns the outcome `o` with some log if and only if `judge` returns `o`. -/
theorem Returns.exists_log_iff (g : Grammar T N) (t : Term T N A)
    (w : Array T) (i : Nat) (o : Outcome A) :
    (∃ log, Returns g t w i (log, o)) ↔ ∃ n, judge g n t w i = some o := by
  simp only [judge_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨log, n, h⟩; exact ⟨n, _, h, rfl⟩
  · rintro ⟨n, ⟨log, _⟩, h, rfl⟩; exact ⟨log, n, h⟩

end Sectio
