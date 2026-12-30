import Sectio.Completeness

/-!
# Kinds of completeness

"The parser finds what is needed" can mean several things. Given a set `C` of needed results
(`Needed`), this file defines four properties of one run, and compares them:

- `Recognizes`: if some result is needed, the parser returns a needed one.
- `ValueComplete`: the value of every needed result is the value that the parser returns.
- `PositionComplete`: the stop position of every needed result is where the parser stops.
- `ResultComplete`: every needed result is the one that the parser returns.

Here a needed result is one that `Spec` allows and that is in `C`. The parser returns at most one
result, so the last three also say that the needed results agree in value, in position, or in both.

What holds in general:

- `ResultComplete` is `ValueComplete` and `PositionComplete` together (`resultComplete_iff`).
- `ResultComplete` is `Recognizes` and the uniqueness of the needed result
  (`resultComplete_iff_unique`).
- `PositionComplete` implies `Recognizes` if `C` depends only on the position, and `ValueComplete`
  does if `C` depends only on the value. Neither does for every `C`.
- If the whole input must be read, `Recognizes` and `PositionComplete` are the same
  (`recognizes_all_iff`), and only the value can still be wrong.

There is no fifth property for what may follow the parser. `p` is `ResultComplete` exactly if
`p >>= k` recognizes for every `k` that recognizes by itself (`resultComplete_iff_context`).
If `k` cannot see the value, this gives exactly `PositionComplete` (`positionComplete_iff_context`).

None of the four says that the parser returns if nothing is needed (`resultComplete_not_returns`).
`Lossless` is sufficient for all four, and also says that the parser returns.
-/

namespace Sectio

variable {T : Type} {N : Type → Type} {A B : Type}

/-! ## Definitions -/

/-- The parser of `t`, started at `i`, succeeds with `a` and stops at `j`. -/
def Finds (g : Grammar T N) (t : Term T N A) : Rel T A :=
  fun w i a j => ∃ log, Returns g t w i (log, .success a j)

/-- If some result is needed, the parser returns a needed one. -/
def Recognizes (g : Grammar T N) (w : Array T) (t : Term T N A) (i : Nat) (C : Needed A) : Prop :=
  (∃ a j, Spec g t w i a j ∧ C a j) → ∃ a j, Finds g t w i a j ∧ C a j

/-- The value of every needed result is the value that the parser returns. -/
def ValueComplete (g : Grammar T N) (w : Array T) (t : Term T N A) (i : Nat) (C : Needed A) :
    Prop :=
  ∀ a j, Spec g t w i a j → C a j → ∃ k, Finds g t w i a k

/-- The stop position of every needed result is where the parser stops. -/
def PositionComplete (g : Grammar T N) (w : Array T) (t : Term T N A) (i : Nat) (C : Needed A) :
    Prop :=
  ∀ a j, Spec g t w i a j → C a j → ∃ b, Finds g t w i b j

/-- Every needed result is the one that the parser returns. -/
def ResultComplete (g : Grammar T N) (w : Array T) (t : Term T N A) (i : Nat) (C : Needed A) :
    Prop :=
  ∀ a j, Spec g t w i a j → C a j → Finds g t w i a j

/-- Every result is needed. -/
def Needed.any : Needed A := fun _ _ => True

variable {g : Grammar T N} {w : Array T} {t : Term T N A} {i : Nat} {C D : Needed A}

theorem Finds.unique {a b : A} {j k : Nat} (ha : Finds g t w i a j) (hb : Finds g t w i b k) :
    a = b ∧ j = k := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  simpa using congrArg Prod.snd (ha.unique hb)

theorem Finds.spec {a : A} {j : Nat} (hi : i ≤ w.size) (h : Finds g t w i a j) :
    Spec g t w i a j :=
  soundness hi h.choose_spec

/-- `p >>= k` succeeds exactly if `p` does, and then `k`. -/
theorem Finds.bind_iff {p : Term T N A} {k : A → Term T N B} {b : B} {j : Nat} :
    Finds g (.bind p k) w i b j ↔ ∃ a m, Finds g p w i a m ∧ Finds g (k a) w m b j := by
  constructor
  · rintro ⟨log, h⟩
    obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
    rw [← hρ] at h
    simp only [runWith] at h
    split at h
    · simp at h
    · next hp =>
      obtain ⟨⟨_, _⟩, hk, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact ⟨_, _, ⟨_, (hρ ..).mp hp⟩, _, (hρ ..).mp hk⟩
    · simp at h
    · simp at h
  · rintro ⟨a, m, ⟨_, hp⟩, _, hk⟩
    exact ⟨_, hp.bind_success hk⟩

/-! ## Implications -/

theorem ResultComplete.value (h : ResultComplete g w t i C) : ValueComplete g w t i C :=
  fun a j hs hC => ⟨j, h a j hs hC⟩

theorem ResultComplete.position (h : ResultComplete g w t i C) : PositionComplete g w t i C :=
  fun a j hs hC => ⟨a, h a j hs hC⟩

theorem ResultComplete.recognizes (h : ResultComplete g w t i C) : Recognizes g w t i C :=
  fun ⟨a, j, hs, hC⟩ => ⟨a, j, h a j hs hC, hC⟩

/-- Completeness for the value and for the position, taken together, is completeness for the
result, because the parser returns only one. -/
theorem resultComplete_iff :
    ResultComplete g w t i C ↔ ValueComplete g w t i C ∧ PositionComplete g w t i C := by
  refine ⟨fun h => ⟨h.value, h.position⟩, fun ⟨hv, hp⟩ a j hs hC => ?_⟩
  obtain ⟨k, hk⟩ := hv a j hs hC
  obtain ⟨b, hb⟩ := hp a j hs hC
  exact (hk.unique hb).2 ▸ hk

/-- What separates `Recognizes` from `ResultComplete` is the uniqueness of the needed result. -/
theorem resultComplete_iff_unique (hi : i ≤ w.size) :
    ResultComplete g w t i C ↔ Recognizes g w t i C ∧
      ∀ a j b k, Spec g t w i a j → C a j → Spec g t w i b k → C b k → a = b ∧ j = k := by
  refine ⟨fun h => ⟨h.recognizes, fun a j b k ha hCa hb hCb =>
      (h a j ha hCa).unique (h b k hb hCb)⟩, fun ⟨hr, hu⟩ a j hs hC => ?_⟩
  obtain ⟨b, k, hb, hCb⟩ := hr ⟨a, j, hs, hC⟩
  obtain ⟨rfl, rfl⟩ := hu a j b k hs hC (hb.spec hi) hCb
  exact hb

/-- If only the position decides what is needed, `PositionComplete` implies `Recognizes`.
For other sets it may not (`position_not_recognizes`). -/
theorem PositionComplete.recognizes {S : Nat → Prop}
    (h : PositionComplete g w t i fun _ j => S j) : Recognizes g w t i fun _ j => S j :=
  fun ⟨a, j, hs, hS⟩ => (h a j hs hS).elim fun b hb => ⟨b, j, hb, hS⟩

/-- If only the value decides what is needed, `ValueComplete` implies `Recognizes`.
For other sets it may not (`value_not_recognizes`). -/
theorem ValueComplete.recognizes {S : A → Prop}
    (h : ValueComplete g w t i fun a _ => S a) : Recognizes g w t i fun a _ => S a :=
  fun ⟨a, j, hs, hS⟩ => (h a j hs hS).elim fun k hk => ⟨a, k, hk, hS⟩

/-- If the whole input must be read, there is only one position to find. -/
theorem recognizes_all_iff : Recognizes g w t i (.all w) ↔ PositionComplete g w t i (.all w) := by
  refine ⟨fun h a j hs hj => ?_, PositionComplete.recognizes (S := (· = w.size))⟩
  obtain ⟨b, k, hb, hk⟩ := h ⟨a, j, hs, hj⟩
  cases hj
  cases hk
  exact ⟨b, hb⟩

/-! ## Counterexamples to the converses

They need neither rules nor `abort`. The input is empty or has one token. -/

section Counterexamples

/-- Two values at the same position. -/
private def twoValues : Term Char NoRule Nat := .orElse (.pure 0) (.pure 1)

/-- The same value at two positions. -/
private def twoPositions : Term Char NoRule Nat := .orElse (.pure 0) (.bind .item fun _ => .pure 0)

/-- Two values, each at its own position. -/
private def twoResults : Term Char NoRule Nat := .orElse (.pure 0) (.bind .item fun _ => .pure 1)

private theorem finds_zero {t : Term Char NoRule Nat} {w : Array Char} {a j : Nat}
    (h : Finds noRules t w 0 0 0) : Finds noRules t w 0 a j ↔ a = 0 ∧ j = 0 :=
  ⟨fun h' => h'.unique h, by rintro ⟨rfl, rfl⟩; exact h⟩

private theorem twoValues_finds {w : Array Char} {a j : Nat} :
    Finds noRules twoValues w 0 a j ↔ a = 0 ∧ j = 0 :=
  finds_zero ⟨none, 0, rfl⟩

private theorem twoPositions_finds {w : Array Char} {a j : Nat} :
    Finds noRules twoPositions w 0 a j ↔ a = 0 ∧ j = 0 :=
  finds_zero ⟨none, 0, rfl⟩

private theorem twoResults_finds {w : Array Char} {a j : Nat} :
    Finds noRules twoResults w 0 a j ↔ a = 0 ∧ j = 0 :=
  finds_zero ⟨none, 0, rfl⟩

private theorem twoValues_spec {w : Array Char} {a j : Nat} :
    Spec noRules twoValues w 0 a j ↔ (a = 0 ∨ a = 1) ∧ j = 0 := by
  simp [twoValues, Spec.orElse_iff, Spec.pure_iff, or_and_right]

private theorem twoPositions_spec {a j : Nat} :
    Spec noRules twoPositions #['x'] 0 a j ↔ a = 0 ∧ (j = 0 ∨ j = 1) := by
  simp only [twoPositions, Spec.orElse_iff, Spec.bind_iff, Spec.item_iff, Spec.pure_iff]
  constructor
  · rintro (⟨ha, hj, -⟩ | ⟨_, _, ⟨-, rfl⟩, ha, hj, -⟩)
    · exact ⟨ha, .inl hj⟩
    · exact ⟨ha, .inr hj⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact .inl ⟨rfl, rfl, by simp⟩
    · exact .inr ⟨'x', 1, ⟨rfl, rfl⟩, rfl, rfl, by simp⟩

private theorem twoResults_spec {a j : Nat} :
    Spec noRules twoResults #['x'] 0 a j ↔ (a = 0 ∧ j = 0) ∨ (a = 1 ∧ j = 1) := by
  simp only [twoResults, Spec.orElse_iff, Spec.bind_iff, Spec.item_iff, Spec.pure_iff]
  constructor
  · rintro (⟨ha, hj, -⟩ | ⟨_, _, ⟨-, rfl⟩, ha, hj, -⟩)
    · exact .inl ⟨ha, hj⟩
    · exact .inr ⟨ha, hj⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl ⟨rfl, rfl, by simp⟩
    · exact .inr ⟨'x', 1, ⟨rfl, rfl⟩, rfl, rfl, by simp⟩

/-- `PositionComplete` does not imply `ValueComplete`, even if the whole input must be read. -/
theorem position_not_value : ∃ (t : Term Char NoRule Nat) (w : Array Char),
    PositionComplete noRules w t 0 (.all w) ∧ ¬ ValueComplete noRules w t 0 (.all w) := by
  refine ⟨twoValues, #[], fun a j hs _ => ⟨0, twoValues_finds.mpr ⟨rfl, (twoValues_spec.mp hs).2⟩⟩,
    fun h => ?_⟩
  obtain ⟨_, h⟩ := h 1 0 (twoValues_spec.mpr ⟨.inr rfl, rfl⟩) rfl
  simpa using (twoValues_finds.mp h).1

/-- `ValueComplete` implies neither `PositionComplete` nor `Recognizes`, even if the whole input
must be read. The parser returns the right value, but stops too early. -/
theorem value_not_recognizes : ∃ (t : Term Char NoRule Nat) (w : Array Char),
    ValueComplete noRules w t 0 (.all w) ∧ ¬ PositionComplete noRules w t 0 (.all w) ∧
      ¬ Recognizes noRules w t 0 (.all w) := by
  have h : ¬ PositionComplete noRules #['x'] twoPositions 0 (.all #['x']) := fun h => by
    obtain ⟨_, h⟩ := h 0 1 (twoPositions_spec.mpr ⟨rfl, .inr rfl⟩) rfl
    simpa using (twoPositions_finds.mp h).2
  exact ⟨twoPositions, #['x'],
    fun a j hs _ => ⟨0, twoPositions_finds.mpr ⟨(twoPositions_spec.mp hs).1, rfl⟩⟩,
    h, fun hr => h (recognizes_all_iff.mp hr)⟩

/-- `PositionComplete` does not imply `Recognizes` if the value matters: here only 1 is needed,
and the parser returns 0 at the same position. -/
theorem position_not_recognizes : ∃ (t : Term Char NoRule Nat) (w : Array Char) (C : Needed Nat),
    PositionComplete noRules w t 0 C ∧ ¬ Recognizes noRules w t 0 C := by
  refine ⟨twoValues, #[], fun a _ => a = 1,
    fun a j hs _ => ⟨0, twoValues_finds.mpr ⟨rfl, (twoValues_spec.mp hs).2⟩⟩, fun h => ?_⟩
  obtain ⟨a, j, h, ha⟩ := h ⟨1, 0, twoValues_spec.mpr ⟨.inr rfl, rfl⟩, rfl⟩
  have := (twoValues_finds.mp h).1
  omega

/-- `Recognizes` implies neither `ValueComplete` nor `PositionComplete`. -/
theorem recognizes_not_complete : ∃ (t : Term Char NoRule Nat) (w : Array Char),
    Recognizes noRules w t 0 .any ∧ ¬ ValueComplete noRules w t 0 .any ∧
      ¬ PositionComplete noRules w t 0 .any := by
  have hs := twoResults_spec.mpr (.inr ⟨rfl, rfl⟩)
  refine ⟨twoResults, #['x'], fun _ => ⟨0, 0, twoResults_finds.mpr ⟨rfl, rfl⟩, trivial⟩,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, h⟩ := h 1 1 hs trivial
    simpa using (twoResults_finds.mp h).1
  · obtain ⟨_, h⟩ := h 1 1 hs trivial
    simpa using (twoResults_finds.mp h).2

private inductive LoopRule : Type → Type
  | loop : LoopRule Unit

private def loopGrammar : Grammar Char LoopRule
  | _, .loop => .rule .loop

/-- `ResultComplete` does not imply that the parser returns. The rule `r = r` has no result
according to `Spec`, so there is nothing to miss, but its parser diverges. -/
theorem resultComplete_not_returns :
    ∃ (N : Type → Type) (g : Grammar Char N) (t : Term Char N Unit) (w : Array Char),
      (∀ C, ResultComplete g w t 0 C) ∧ ¬ ∃ x, Returns g t w 0 x := by
  refine ⟨LoopRule, loopGrammar, .rule .loop, #[], fun C a j ⟨n, h⟩ => ?_, fun ⟨x, n, h⟩ => ?_⟩
  · induction n with
    | zero => exact h.elim
    | succ n ih => exact ih h
  · induction n with
    | zero => simp [run, runWith, runRules] at h
    | succ n ih => exact ih h

end Counterexamples

/-! ## What `Lossless` guarantees -/

/-- `Lossless` is sufficient for `ResultComplete`, and so for the other three.
It is not necessary (`lossless_not_necessary`). -/
theorem Lossless.resultComplete (h : Lossless g w t i C) : ResultComplete g w t i C := by
  intro a j hs hC
  obtain ⟨log, o, ht, d⟩ := h.decides
  exact ⟨log, d a j hs hC ▸ ht⟩

/-! ## What may follow

A continuation `k` needs the results in `Needed.before g w k D` from `p`, where `D` is what is
needed from `p >>= k`. -/

section Context

variable {p : Term T N A}

/-- If `p >>= k` recognizes, then `p` returns a result from which `k` can go on, if there is one.
This holds for every `k`. -/
theorem Recognizes.of_bind {k : A → Term T N B} {D : Needed B} (hi : i ≤ w.size)
    (h : Recognizes g w (.bind p k) i D) : Recognizes g w p i (.before g w k D) := by
  rintro ⟨a, m, hp, b, j, hk, hD⟩
  obtain ⟨b, j, hb, hD⟩ := h ⟨b, j, Spec.bind_iff.mpr ⟨a, m, hp, hk⟩, hD⟩
  obtain ⟨a, m, hp, hk⟩ := Finds.bind_iff.mp hb
  exact ⟨a, m, hp, b, j, hk.spec (hp.spec hi).bounds.2, hD⟩

/-- The converse needs a `k` that recognizes by itself. -/
theorem Recognizes.bind {k : A → Term T N B} {D : Needed B}
    (hp : Recognizes g w p i (.before g w k D))
    (hk : ∀ a m, Finds g p w i a m → Recognizes g w (k a) m D) :
    Recognizes g w (.bind p k) i D := by
  rintro ⟨b, j, hs, hD⟩
  obtain ⟨a, m, hpa, hka⟩ := Spec.bind_iff.mp hs
  obtain ⟨a, m, hpa, b, j, hka, hD⟩ := hp ⟨a, m, hpa, b, j, hka, hD⟩
  obtain ⟨b, j, hka, hD⟩ := hk a m hpa ⟨b, j, hka, hD⟩
  exact ⟨b, j, Finds.bind_iff.mpr ⟨a, m, hpa, hka⟩, hD⟩

/-- `ResultComplete` is preserved by `>>=`. The converse fails: in
`(pure 0 ⊕ pure 1) >>= fun _ => pure 5`, the lost result does not matter. -/
theorem ResultComplete.bind {k : A → Term T N B} {D : Needed B}
    (hp : ResultComplete g w p i (.before g w k D))
    (hk : ∀ a m, Finds g p w i a m → ResultComplete g w (k a) m D) :
    ResultComplete g w (.bind p k) i D := by
  intro b j hs hD
  obtain ⟨a, m, hpa, hka⟩ := Spec.bind_iff.mp hs
  have hpa := hp a m hpa ⟨b, j, hka, hD⟩
  exact Finds.bind_iff.mpr ⟨a, m, hpa, hk a m hpa b j hka hD⟩

open Classical in
/-- Succeeds without reading if the value and the position are in `P`, and fails recoverably
otherwise. -/
private noncomputable def check (P : Needed A) (a : A) : Term T N Unit :=
  .bind .position fun m => if P a m then .pure () else .empty

private theorem check_spec {P : Needed A} {a : A} {m j : Nat} {u : Unit} :
    Spec g (check P a) w m u j ↔ P a m ∧ j = m ∧ m ≤ w.size := by
  simp only [check, Spec.bind_iff, Spec.position_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl, hm⟩, h⟩
    split at h
    · next hP => exact ⟨hP, (Spec.pure_iff.mp h).2.1, hm⟩
    · exact (Spec.not_empty h).elim
  · rintro ⟨hP, rfl, hm⟩
    exact ⟨_, _, ⟨rfl, rfl, hm⟩, by rw [ite_eq_left hP]; exact Spec.pure_iff.mpr ⟨rfl, rfl, hm⟩⟩

private theorem check_recognizes (P : Needed A) (a : A) (m : Nat) :
    Recognizes g w (check P a) m .any := by
  rintro ⟨u, j, hs, -⟩
  obtain ⟨hP, rfl, -⟩ := check_spec.mp hs
  exact ⟨(), j, ⟨none, 0, by simp [run, runWith, check, hP, Log.join]⟩, trivial⟩

/-- With `check P` after it, `p` has to provide a result in `P`. -/
private theorem Recognizes.of_check {P : Needed A} (hi : i ≤ w.size)
    (h : Recognizes g w (.bind p (check P)) i .any) : Recognizes g w p i P := by
  rintro ⟨a, m, hs, hP⟩
  obtain ⟨a, m, hf, _, _, hc, -⟩ := h.of_bind hi
    ⟨a, m, hs, (), m, check_spec.mpr ⟨hP, rfl, hs.bounds.2⟩, trivial⟩
  exact ⟨a, m, hf, (check_spec.mp hc).1⟩

/-- **Completeness in context.** `p` is complete for the results in `C` exactly if `p >>= k`
recognizes for every continuation `k` that recognizes by itself and can only go on from `C`.

That `k` recognizes by itself is necessary (`context_not_recognizes`). -/
theorem resultComplete_iff_context_within (hi : i ≤ w.size) :
    ResultComplete g w p i C ↔ ∀ (B : Type) (k : A → Term T N B),
      (∀ a m, m ≤ w.size → Recognizes g w (k a) m .any) →
      (∀ a m b j, Spec g (k a) w m b j → C a m) →
      Recognizes g w (.bind p k) i .any := by
  constructor
  · intro h B k hk hC
    refine .bind (ResultComplete.recognizes fun a m hs ⟨b, j, hka, _⟩ => h a m hs (hC a m b j hka))
      fun a m hf => hk a m (hf.spec hi).bounds.2
  · intro h a j hs hC
    -- The continuation accepts exactly this result.
    obtain ⟨b, k, hf, rfl, rfl⟩ := Recognizes.of_check (P := fun b k => b = a ∧ k = j) hi
      (h Unit _ (fun b m _ => check_recognizes _ b m) fun b m _ _ hb => by
        obtain ⟨⟨rfl, rfl⟩, -⟩ := check_spec.mp hb
        exact hC) ⟨a, j, hs, rfl, rfl⟩
    exact hf

/-- `p` is complete for all of its results exactly if `p >>= k` recognizes for every continuation
`k` that recognizes by itself. -/
theorem resultComplete_iff_context (hi : i ≤ w.size) :
    ResultComplete g w p i .any ↔ ∀ (B : Type) (k : A → Term T N B),
      (∀ a m, m ≤ w.size → Recognizes g w (k a) m .any) → Recognizes g w (.bind p k) i .any :=
  (resultComplete_iff_context_within hi).trans
    ⟨fun h B k hk => h B k hk fun _ _ _ _ _ => trivial, fun h B k hk _ => h B k hk⟩

/-- If the continuation cannot see the value, only the position matters. -/
theorem positionComplete_iff_context (hi : i ≤ w.size) :
    PositionComplete g w p i .any ↔ ∀ (B : Type) (q : Term T N B),
      (∀ m, m ≤ w.size → Recognizes g w q m .any) →
      Recognizes g w (.bind p fun _ => q) i .any := by
  constructor
  · intro h B q hq
    exact .bind (PositionComplete.recognizes (S := fun m => ∃ b j, Spec g q w m b j ∧ True)
      fun a m hs _ => h a m hs trivial) fun a m hf => hq m (hf.spec hi).bounds.2
  · intro h a j hs _
    obtain ⟨b, k, hf, rfl⟩ := Recognizes.of_check (P := fun _ k => k = j) hi
      (h Unit (check (fun (_ : Unit) k => k = j) ()) fun m _ => check_recognizes _ _ m)
      ⟨a, j, hs, rfl⟩
    exact ⟨b, hf⟩

/-- The continuation must recognize by itself. After `pure ()`, which is complete, the term
`abort ⊕ pure ()` still fails although `Spec` lets it succeed. -/
theorem context_not_recognizes :
    ∃ (p : Term Char NoRule Unit) (k : Unit → Term Char NoRule Unit) (w : Array Char),
      ResultComplete noRules w p 0 .any ∧ ¬ Recognizes noRules w (.bind p k) 0 .any := by
  refine ⟨.pure (), fun _ => .orElse .abort (.pure ()), #[],
    (Lossless.pure ..).resultComplete, fun h => ?_⟩
  obtain ⟨_, _, ⟨_, hf⟩, -⟩ := h ⟨(), 0, Spec.bind_iff.mpr ⟨(), 0, Spec.pure_iff.mpr
    ⟨rfl, rfl, Nat.le_refl _⟩, Spec.orElse_iff.mpr (.inr (Spec.pure_iff.mpr
    ⟨rfl, rfl, Nat.le_refl _⟩))⟩, trivial⟩
  simpa using hf.unique (y := (none, .committed)) ⟨0, rfl⟩

/-- `eof` is not such a continuation either, because `Spec` lets it succeed everywhere.
To read the whole input, use `Needed.all`. -/
theorem eof_not_recognizes (hi : i < w.size) : ¬ Recognizes g w .eof i .any := by
  intro h
  obtain ⟨_, _, ⟨_, hf⟩, -⟩ := h ⟨(), i, Spec.eof (Nat.le_of_lt hi), trivial⟩
  have := (hf.eof_end (Nat.le_of_lt hi)).1
  omega

/-- "Every continuation" is a strong demand. Where `p` succeeds and consumes input, `many p` misses
the position where it stops at once, so it does not even satisfy `PositionComplete`. -/
theorem many_not_positionComplete {r : N (List A)} (hr : g _ r = .manyBody p (.rule r))
    (hi : i ≤ w.size) {a : A} {j : Nat} (hp : Finds g p w i a j) (hij : i < j) :
    ¬ PositionComplete g w (.rule r) i .any := by
  intro h
  obtain ⟨xs, log, hf⟩ := h [] i (by
    rw [Spec.rule_iff, hr]
    exact Spec.orElse_iff.mpr (.inr (Spec.pure_iff.mpr ⟨rfl, rfl, hi⟩))) trivial
  rw [Returns.rule_iff, hr] at hf
  obtain ⟨_, hp⟩ := hp
  have hj := (hp.bounds hi).2
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  rw [← hρ] at hp hf
  simp only [Term.manyBody, Term.someOf, runWith, hp] at hf
  cases hm : ρ _ r w j with
  | none => simp [hm] at hf
  | some x =>
    obtain ⟨log, _ | _ | _⟩ := x
    · -- The rest of the repetition starts at `j`, so it cannot stop at `i`.
      have := (Returns.bounds hj ((hρ _ (.rule r) ..).mp hm)).1
      simp [hm] at hf
      omega
    · exact many_not_recoverable hr log ((hρ _ (.rule r) ..).mp hm)
    · simp [hm] at hf

end Context

/-! ## A restricted set of continuations

If only some continuations are allowed, let `C x` be what the continuation `x` needs. Completeness
for all of them is completeness for the union, except for `Recognizes`. -/

section Union

variable {X : Type _} {C : X → Needed A}

theorem resultComplete_union :
    ResultComplete g w t i (fun a j => ∃ x, C x a j) ↔ ∀ x, ResultComplete g w t i (C x) :=
  ⟨fun h x a j hs hC => h a j hs ⟨x, hC⟩, fun h a j hs ⟨x, hC⟩ => h x a j hs hC⟩

theorem valueComplete_union :
    ValueComplete g w t i (fun a j => ∃ x, C x a j) ↔ ∀ x, ValueComplete g w t i (C x) :=
  ⟨fun h x a j hs hC => h a j hs ⟨x, hC⟩, fun h a j hs ⟨x, hC⟩ => h x a j hs hC⟩

theorem positionComplete_union :
    PositionComplete g w t i (fun a j => ∃ x, C x a j) ↔ ∀ x, PositionComplete g w t i (C x) :=
  ⟨fun h x a j hs hC => h a j hs ⟨x, hC⟩, fun h a j hs ⟨x, hC⟩ => h x a j hs hC⟩

/-- For `Recognizes`, only this direction holds (`recognizes_union_not_each`). -/
theorem Recognizes.union (h : ∀ x, Recognizes g w t i (C x)) :
    Recognizes g w t i fun a j => ∃ x, C x a j :=
  fun ⟨a, j, hs, x, hC⟩ => (h x ⟨a, j, hs, hC⟩).elim fun b ⟨k, hf, hC⟩ => ⟨b, k, hf, x, hC⟩

/-- `pure 0 ⊕ pure 1` returns something in the union of `{0}` and `{1}`, but nothing in `{1}`. -/
theorem recognizes_union_not_each :
    ∃ (t : Term Char NoRule Nat) (w : Array Char) (C : Bool → Needed Nat),
      Recognizes noRules w t 0 (fun a j => ∃ x, C x a j) ∧
        ¬ ∀ x, Recognizes noRules w t 0 (C x) := by
  refine ⟨twoValues, #[], fun x a _ => a = x.toNat,
    fun _ => ⟨0, 0, twoValues_finds.mpr ⟨rfl, rfl⟩, false, rfl⟩, fun h => ?_⟩
  obtain ⟨a, j, h, ha⟩ := h true ⟨1, 0, twoValues_spec.mpr ⟨.inr rfl, rfl⟩, rfl⟩
  have := (twoValues_finds.mp h).1
  simp at ha
  omega

/-- For a restricted set, `ResultComplete` for the union is sufficient for each `p >>= k` to
recognize, but not necessary, unlike in `resultComplete_iff_context`. If `fun _ => pure ()` is the
only continuation, it does not matter which value `pure 0 ⊕ pure 1` returns. -/
theorem context_not_resultComplete :
    ∃ (p : Term Char NoRule Nat) (k : Nat → Term Char NoRule Unit) (w : Array Char),
      Recognizes noRules w (.bind p k) 0 .any ∧
        ¬ ResultComplete noRules w p 0 (.before noRules w k .any) := by
  refine ⟨twoValues, fun _ => .pure (), #[],
    fun _ => ⟨(), 0, Finds.bind_iff.mpr ⟨0, 0, twoValues_finds.mpr ⟨rfl, rfl⟩, none, 0, rfl⟩,
      trivial⟩, fun h => ?_⟩
  have := h 1 0 (twoValues_spec.mpr ⟨.inr rfl, rfl⟩)
    ⟨(), 0, Spec.pure_iff.mpr ⟨rfl, rfl, Nat.le_refl _⟩, trivial⟩
  simpa using (twoValues_finds.mp this).1

end Union

end Sectio
