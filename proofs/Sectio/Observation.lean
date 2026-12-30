import Sectio.CompletenessKinds

/-!
# Completeness for what is observed

In `(p ⊕ q) >>= fun _ => pure ()`, what follows ignores the value, so it does no harm if `p` and `q`
return different values. `Lossless` still counts the value of `q` as lost, because it asks which
results are needed, and compares the results themselves.

`Preserves g w t i K` compares what can be observed in the end instead. The observation `K a j r`
says that the result `a`, stopping at `j`, can lead to `r`. The condition asks that the run returns,
and that whatever a discarded result can lead to, a result of the chosen side can lead to as well.

- It is sufficient: everything that can be observed according to `Spec` can be observed from the
  result that the parser returns (`Preserves.complete`).
- The choice of `K` gives each kind of completeness in `CompletenessKinds.lean`. For the value and
  for the position, the conclusion also includes `Recognizes`, which `ValueComplete` and
  `PositionComplete` do not imply for every `C` (`valueObservation_iff`, `positionObservation_iff`).
- It is weaker than `Lossless`, which implies it for every observation of needed results
  (`Lossless.preserves`). The converse is false (`preserves_not_lossless`). In return, `Lossless`
  also gives the uniqueness of the needed result, and `Preserves` does not.
- It is not necessary (`preserves_not_necessary`), because it does not allow `p ⊕ q` to recover from
  a loss inside `p` by running `q`. `ObservationExact.lean` shows that this is the only gap.
-/

namespace Sectio

variable {T : Type} {N : Type → Type} {A B R S : Type}

/-! ## The condition -/

/-- `K a j r` says that the result `a`, stopping at `j`, can lead to `r`. -/
abbrev Observation (A R : Type) := A → Nat → R → Prop

/-- What can be observed from `t`, started at `i`, according to `Spec`. -/
def Observable (g : Grammar T N) (w : Array T) (t : Term T N A) (i : Nat) (K : Observation A R)
    (r : R) : Prop :=
  ∃ a j, Spec g t w i a j ∧ K a j r

/-- What a result of `p` can lead to in `p >>= k`. -/
def Observation.before (g : Grammar T N) (w : Array T) (k : A → Term T N B) (K : Observation B R) :
    Observation A R :=
  fun a m => Observable g w (k a) m K

/-- `Preserves g w t i K`: the parser of `t` returns at `i`, and no choice that it reaches loses
anything that can be observed through `K`. For a choice `p ⊕ q`, this depends on the outcome of `p`:

- success: whatever can be observed from `q` can be observed from `p`.
- recoverable: nothing is discarded, because `q` runs.
- committed: nothing can be observed from `q`. -/
inductive Preserves (g : Grammar T N) (w : Array T) :
    {A : Type} → Term T N A → Nat → Observation A R → Prop where
  | pure {A : Type} (a : A) (i : Nat) (K : Observation A R) : Preserves g w (.pure a) i K
  | empty {A : Type} (i : Nat) (K : Observation A R) : Preserves g w .empty i K
  | abort {A : Type} (i : Nat) (K : Observation A R) : Preserves g w .abort i K
  | expected {A : Type} (l : Label) (i : Nat) (K : Observation A R) :
      Preserves g w (.expected l) i K
  | item (i : Nat) (K : Observation T R) : Preserves g w .item i K
  | position (i : Nat) (K : Observation Nat R) : Preserves g w .position i K
  | bind {A B : Type} {p : Term T N A} {k : A → Term T N B} {i : Nat} {K : Observation B R}
      (hp : Preserves g w p i (.before g w k K))
      (hk : ∀ log a m, Returns g p w i (log, .success a m) → Preserves g w (k a) m K) :
      Preserves g w (.bind p k) i K
  | orElse {A : Type} {p q : Term T N A} {i : Nat} {K : Observation A R}
      (hp : Preserves g w p i K)
      (success : ∀ log a j, Returns g p w i (log, .success a j) →
        ∀ r, Observable g w q i K r → Observable g w p i K r)
      (recoverable : ∀ log, Returns g p w i (log, .recoverable) → Preserves g w q i K)
      (committed : ∀ log, Returns g p w i (log, .committed) → ∀ r, ¬ Observable g w q i K r) :
      Preserves g w (.orElse p q) i K
  | quiet {A : Type} {p : Term T N A} {i : Nat} {K : Observation A R}
      (hp : Preserves g w p i K) : Preserves g w (.quiet p) i K
  | label {A : Type} {l : Label} {p : Term T N A} {i : Nat} {K : Observation A R}
      (hp : Preserves g w p i K) : Preserves g w (.label l p) i K
  | rule {A : Type} {r : N A} {i : Nat} {K : Observation A R}
      (hr : Preserves g w (g A r) i K) : Preserves g w (.rule r) i K

variable {g : Grammar T N} {w : Array T} {t : Term T N A} {i : Nat}

theorem Observable.bind_iff {p : Term T N A} {k : A → Term T N B} {K : Observation B R} {r : R} :
    Observable g w (.bind p k) i K r ↔ Observable g w p i (.before g w k K) r := by
  constructor
  · rintro ⟨b, j, hs, hr⟩
    obtain ⟨a, m, hp, hk⟩ := Spec.bind_iff.mp hs
    exact ⟨a, m, hp, b, j, hk, hr⟩
  · rintro ⟨a, m, hp, b, j, hk, hr⟩
    exact ⟨b, j, Spec.bind_iff.mpr ⟨a, m, hp, hk⟩, hr⟩

theorem Observable.orElse_iff {p q : Term T N A} {K : Observation A R} {r : R} :
    Observable g w (.orElse p q) i K r ↔ Observable g w p i K r ∨ Observable g w q i K r := by
  simp only [Observable, Spec.orElse_iff, or_and_right, exists_or]

/-- **Completeness for what is observed.** Under the condition `Preserves`, the parser returns, and
everything that can be observed according to `Spec` can be observed from the result that the parser
returns. In particular, after a failure there is nothing to observe. -/
theorem Preserves.decides {K : Observation A R} (h : Preserves g w t i K) :
    ∃ log o, Returns g t w i (log, o) ∧
      ∀ r, Observable g w t i K r → ∃ a j, o = .success a j ∧ K a j r := by
  induction h with
  | pure a i K =>
    refine ⟨none, .success a i, ⟨0, rfl⟩, fun r ⟨b, k, h, hr⟩ => ?_⟩
    obtain ⟨rfl, rfl, -⟩ := Spec.pure_iff.mp h
    exact ⟨_, _, rfl, hr⟩
  | empty => exact ⟨_, _, ⟨0, rfl⟩, fun _ ⟨_, _, h, _⟩ => (Spec.not_empty h).elim⟩
  | abort => exact ⟨_, _, ⟨0, rfl⟩, fun _ ⟨_, _, h, _⟩ => (Spec.not_abort h).elim⟩
  | expected => exact ⟨_, _, ⟨0, rfl⟩, fun _ ⟨_, _, h, _⟩ => (Spec.not_expected h).elim⟩
  | item i K =>
    cases hw : w[i]? with
    | some t =>
      refine ⟨none, .success t (i + 1), ⟨0, by simp [run, runWith, hw]⟩, fun r ⟨b, k, h, hr⟩ => ?_⟩
      obtain ⟨hb, rfl⟩ := Spec.item_iff.mp h
      cases hw.symm.trans hb
      exact ⟨_, _, rfl, hr⟩
    | none =>
      refine ⟨none, .recoverable, ⟨0, by simp [run, runWith, hw]⟩, fun r ⟨b, k, h, _⟩ => ?_⟩
      simp [Spec.item_iff, hw] at h
  | position i K =>
    refine ⟨none, .success i i, ⟨0, rfl⟩, fun r ⟨b, k, h, hr⟩ => ?_⟩
    obtain ⟨rfl, rfl, -⟩ := Spec.position_iff.mp h
    exact ⟨_, _, rfl, hr⟩
  | bind _ _ ihp ihk =>
    obtain ⟨log, o, hp, dp⟩ := ihp
    cases o with
    | success a m =>
      obtain ⟨log', o, hk, dk⟩ := ihk _ _ _ hp
      refine ⟨_, o, hp.bind_success hk, fun r h => ?_⟩
      -- `p` may have other results that lead to `r`, but the returned one leads there too.
      obtain ⟨_, _, e, hr⟩ := dp r (Observable.bind_iff.mp h)
      cases e
      exact dk r hr
    | recoverable =>
      refine ⟨_, _, hp.bind_recoverable _, fun r h => ?_⟩
      obtain ⟨_, _, e, -⟩ := dp r (Observable.bind_iff.mp h)
      cases e
    | committed =>
      refine ⟨_, _, hp.bind_committed _, fun r h => ?_⟩
      obtain ⟨_, _, e, -⟩ := dp r (Observable.bind_iff.mp h)
      cases e
  | orElse _ success _ committed ihp ihq =>
    obtain ⟨log, o, hp, dp⟩ := ihp
    cases o with
    | success a j =>
      exact ⟨_, _, hp.orElse_success _, fun r h =>
        (Observable.orElse_iff.mp h).elim (dp r) fun h => dp r (success _ _ _ hp r h)⟩
    | recoverable =>
      obtain ⟨log', o, hq, dq⟩ := ihq _ hp
      exact ⟨_, o, hp.orElse_recoverable hq, fun r h =>
        (Observable.orElse_iff.mp h).elim (fun h => nomatch dp r h) (dq r)⟩
    | committed =>
      exact ⟨_, _, hp.orElse_committed _, fun r h =>
        (Observable.orElse_iff.mp h).elim (dp r) fun h => (committed _ hp r h).elim⟩
  | quiet _ ih =>
    obtain ⟨log, o, hp, dp⟩ := ih
    exact ⟨_, o, hp.quiet, dp⟩
  | label _ ih =>
    obtain ⟨log, o, hp, dp⟩ := ih
    obtain ⟨log', hp⟩ := hp.label _
    exact ⟨log', o, hp, dp⟩
  | rule _ ih =>
    obtain ⟨log, o, hp, dp⟩ := ih
    exact ⟨log, o, (Returns.rule_iff ..).mpr hp,
      fun r ⟨b, k, h, hr⟩ => dp r ⟨b, k, (Spec.rule_iff ..).mp h, hr⟩⟩

/-- Everything that can be observed according to `Spec` can be observed from what the parser
returns. Like the properties in `CompletenessKinds.lean`, this does not say that it returns. -/
def ObservationComplete (g : Grammar T N) (w : Array T) (t : Term T N A) (i : Nat)
    (K : Observation A R) : Prop :=
  ∀ r, Observable g w t i K r → ∃ a j, Finds g t w i a j ∧ K a j r

theorem Preserves.complete {K : Observation A R} (h : Preserves g w t i K) :
    ObservationComplete g w t i K := by
  intro r hr
  obtain ⟨log, o, ht, d⟩ := h.decides
  obtain ⟨a, j, rfl, hK⟩ := d r hr
  exact ⟨a, j, ⟨log, ht⟩, hK⟩

/-- By soundness, the parser and the relation then allow the same observations. -/
theorem Preserves.observable_iff {K : Observation A R} (h : Preserves g w t i K) (hi : i ≤ w.size)
    (r : R) : (∃ a j, Finds g t w i a j ∧ K a j r) ↔ Observable g w t i K r :=
  ⟨fun ⟨a, j, hf, hr⟩ => ⟨a, j, hf.spec hi, hr⟩, h.complete r⟩

/-- A choice loses nothing if `p` can reach whatever can be observed from `q`, or if `p` fails
recoverably. Compare `Lossless.orElse_of_disjoint`. -/
theorem Preserves.orElse_of_covered {p q : Term T N A} {K : Observation A R}
    (hp : Preserves g w p i K) (hq : Preserves g w q i K)
    (h : (∀ r, Observable g w q i K r → Observable g w p i K r) ∨
      ∃ log, Returns g p w i (log, .recoverable)) : Preserves g w (.orElse p q) i K := by
  refine .orElse hp (fun _ _ _ hs => ?_) (fun _ _ => hq) fun _ hc r hr => ?_
  · rcases h with h | ⟨_, h⟩
    · exact h
    · simpa using hs.unique h
  · rcases h with h | ⟨_, h⟩
    · obtain ⟨_, _, ⟨_, hf⟩, -⟩ := hp.complete r (h r hr)
      simpa using hc.unique hf
    · simpa using hc.unique h

/-! ## The four kinds of completeness -/

/-- Observes the value and the position of a needed result. -/
def Needed.result (C : Needed A) : Observation A (A × Nat) := fun a j r => C a j ∧ (a, j) = r

/-- Observes the value of a needed result. -/
def Needed.value (C : Needed A) : Observation A A := fun a j r => C a j ∧ a = r

/-- Observes the position of a needed result. -/
def Needed.position (C : Needed A) : Observation A Nat := fun a j r => C a j ∧ j = r

/-- Observes only that a needed result was reached. -/
def Needed.reached (C : Needed A) : Observation A Unit := fun a j _ => C a j

variable {C : Needed A}

theorem resultObservation_iff :
    ObservationComplete g w t i C.result ↔ ResultComplete g w t i C := by
  constructor
  · intro h a j hs hC
    obtain ⟨_, _, hf, -, e⟩ := h (a, j) ⟨a, j, hs, hC, rfl⟩
    cases e
    exact hf
  · rintro h _ ⟨a, j, hs, hC, rfl⟩
    exact ⟨a, j, h a j hs hC, hC, rfl⟩

theorem reachedObservation_iff :
    ObservationComplete g w t i C.reached ↔ Recognizes g w t i C :=
  ⟨fun h hs => h () hs, fun h _ hs => h hs⟩

/-- Observing the value also asks that the returned result is needed. `ValueComplete` alone does not
say this (`value_not_recognizes`). -/
theorem valueObservation_iff :
    ObservationComplete g w t i C.value ↔ ValueComplete g w t i C ∧ Recognizes g w t i C := by
  constructor
  · refine fun h => ⟨fun a j hs hC => ?_, fun ⟨a, j, hs, hC⟩ => ?_⟩ <;>
      obtain ⟨_, k, hf, hk, rfl⟩ := h a ⟨a, j, hs, hC, rfl⟩
    · exact ⟨k, hf⟩
    · exact ⟨_, k, hf, hk⟩
  · rintro ⟨hv, hr⟩ _ ⟨a, j, hs, hC, rfl⟩
    obtain ⟨k, hk⟩ := hv a j hs hC
    obtain ⟨b, m, hf, hC⟩ := hr ⟨a, j, hs, hC⟩
    exact ⟨b, m, hf, hC, (hf.unique hk).1⟩

/-- Observing the position also asks that the returned result is needed. `PositionComplete` alone
does not say this (`position_not_recognizes`). -/
theorem positionObservation_iff :
    ObservationComplete g w t i C.position ↔
      PositionComplete g w t i C ∧ Recognizes g w t i C := by
  constructor
  · refine fun h => ⟨fun a j hs hC => ?_, fun ⟨a, j, hs, hC⟩ => ?_⟩ <;>
      obtain ⟨b, _, hf, hb, rfl⟩ := h j ⟨a, j, hs, hC, rfl⟩
    · exact ⟨b, hf⟩
    · exact ⟨b, _, hf, hb⟩
  · rintro ⟨hp, hr⟩ _ ⟨a, j, hs, hC, rfl⟩
    obtain ⟨b, hb⟩ := hp a j hs hC
    obtain ⟨c, m, hf, hC⟩ := hr ⟨a, j, hs, hC⟩
    exact ⟨c, m, hf, hC, (hf.unique hb).2⟩

/-- If the value alone decides what is needed, observing the value is exactly `ValueComplete`. -/
theorem valueObservation_iff_of_value {P : A → Prop} :
    ObservationComplete g w t i (Needed.value fun a _ => P a) ↔
      ValueComplete g w t i fun a _ => P a :=
  valueObservation_iff.trans ⟨And.left, fun h => ⟨h, h.recognizes⟩⟩

/-- If the position alone decides what is needed, for example because the whole input must be read,
observing the position is exactly `PositionComplete`. -/
theorem positionObservation_iff_of_position {P : Nat → Prop} :
    ObservationComplete g w t i (Needed.position (A := A) fun _ j => P j) ↔
      PositionComplete g w t i fun _ j => P j :=
  positionObservation_iff.trans ⟨And.left, fun h => ⟨h, h.recognizes⟩⟩

/-- **Acceptance of the whole input.** If only reaching the end is observed, then `p` followed by
`eof` succeeds exactly if `Spec` lets `p` read the whole input. The values may differ. -/
theorem Preserves.accepts_iff (h : Preserves g w t i (Needed.all w).reached) (hi : i ≤ w.size) :
    (∃ a j, Finds g t.complete w i a j) ↔ ∃ a, Spec g t w i a w.size := by
  constructor
  · rintro ⟨_, _, hf⟩
    obtain ⟨a, m, ht, hf⟩ := Finds.bind_iff.mp hf
    obtain ⟨_, _, ⟨_, he⟩, -⟩ := Finds.bind_iff.mp hf
    obtain ⟨rfl, -⟩ := he.eof_end (ht.spec hi).bounds.2
    exact ⟨a, ht.spec hi⟩
  · rintro ⟨a, hs⟩
    obtain ⟨b, _, hf, rfl⟩ := h.complete () ⟨a, _, hs, rfl⟩
    exact ⟨b, _, Finds.bind_iff.mpr ⟨b, _, hf, Finds.bind_iff.mpr
      ⟨(), _, ⟨_, Returns.eof⟩, none, 0, rfl⟩⟩⟩

/-! ## Changing what is observed -/

/-- **The less is observed, the weaker the condition.** Here `L` sees only what remains of `K` after
`F`. For example, `F` may forget the position. It is enough that this holds for the results of `t`.

Removing observations from some results only is not allowed: `L` could then tell results apart that
are the same for `K`. -/
theorem Preserves.coarsen {K : Observation A R} (h : Preserves g w t i K) (hi : i ≤ w.size)
    (F : R → S → Prop) {L : Observation A S}
    (hL : ∀ a j, Spec g t w i a j → ∀ s, L a j s ↔ ∃ r, K a j r ∧ F r s) :
    Preserves g w t i L := by
  -- The same holds for what can be observed from a term.
  have lift {A : Type} {t : Term T N A} {i : Nat} {K : Observation A R} {L : Observation A S}
      (hL : ∀ a j, Spec g t w i a j → ∀ s, L a j s ↔ ∃ r, K a j r ∧ F r s) (s : S) :
      Observable g w t i L s ↔ ∃ r, Observable g w t i K r ∧ F r s := by
    constructor
    · rintro ⟨a, j, hs, h⟩
      obtain ⟨r, hr, hF⟩ := (hL a j hs s).mp h
      exact ⟨r, ⟨a, j, hs, hr⟩, hF⟩
    · rintro ⟨r, ⟨a, j, hs, hr⟩, hF⟩
      exact ⟨a, j, hs, (hL a j hs s).mpr ⟨r, hr, hF⟩⟩
  induction h with
  | pure => exact .pure ..
  | empty => exact .empty ..
  | abort => exact .abort ..
  | expected => exact .expected ..
  | item => exact .item ..
  | position => exact .position ..
  | bind _ _ ihp ihk =>
    have hk a m hp := lift fun b j hk => hL b j (Spec.bind_iff.mpr ⟨a, m, hp, hk⟩)
    exact .bind (ihp hi hk) fun _ a m hp => ihk _ _ _ hp (hp.bounds hi).2
      fun b j hk => hL b j (Spec.bind_iff.mpr ⟨a, m, soundness hi hp, hk⟩)
  | orElse _ success _ committed ihp ihq =>
    have hp a j h := hL a j (Spec.orElse_iff.mpr (.inl h))
    have hq a j h := hL a j (Spec.orElse_iff.mpr (.inr h))
    refine .orElse (ihp hi hp) (fun _ _ _ h s hs => ?_) (fun _ h => ihq _ h hi hq)
      fun _ h s hs => ?_ <;> obtain ⟨r, hr, hF⟩ := (lift hq s).mp hs
    · exact (lift hp s).mpr ⟨r, success _ _ _ h r hr, hF⟩
    · exact committed _ h r hr
  | quiet _ ih => exact .quiet (ih hi hL)
  | label _ ih => exact .label (ih hi hL)
  | rule _ ih => exact .rule (ih hi fun a j h => hL a j ((Spec.rule_iff ..).mpr h))

/-- Only the observations from results of `t` matter. -/
theorem Preserves.congr {K L : Observation A R} (h : Preserves g w t i K) (hi : i ≤ w.size)
    (hL : ∀ a j, Spec g t w i a j → ∀ r, L a j r ↔ K a j r) : Preserves g w t i L :=
  h.coarsen hi Eq fun a j hs r => by simp [hL a j hs]

/-- The condition for the value and the position is the strictest of the four. -/
theorem Preserves.value_of_result (h : Preserves g w t i C.result) (hi : i ≤ w.size) :
    Preserves g w t i C.value :=
  h.coarsen hi (fun r a => r.1 = a) fun _ _ _ _ => by simp [Needed.result, Needed.value]

theorem Preserves.position_of_result (h : Preserves g w t i C.result) (hi : i ≤ w.size) :
    Preserves g w t i C.position :=
  h.coarsen hi (fun r j => r.2 = j) fun _ _ _ _ => by simp [Needed.result, Needed.position]

theorem Preserves.reached_of_value (h : Preserves g w t i C.value) (hi : i ≤ w.size) :
    Preserves g w t i C.reached :=
  h.coarsen hi (fun _ _ => True) fun _ _ _ _ => by simp [Needed.value, Needed.reached]

theorem Preserves.reached_of_position (h : Preserves g w t i C.position) (hi : i ≤ w.size) :
    Preserves g w t i C.reached :=
  h.coarsen hi (fun _ _ => True) fun _ _ _ _ => by simp [Needed.position, Needed.reached]

/-! ## Comparison with `Lossless` -/

/-- `Lossless` implies the condition for everything that can be observed from the needed results.
So the theorems that establish `Lossless`, such as the one for LL(1) grammars, also apply here. -/
theorem Lossless.preserves (h : Lossless g w t i C) {K : Observation A R}
    (hK : ∀ a j r, K a j r → C a j) : Preserves g w t i K := by
  induction h with
  | pure => exact .pure ..
  | empty => exact .empty ..
  | abort => exact .abort ..
  | expected => exact .expected ..
  | item => exact .item ..
  | position => exact .position ..
  | bind _ _ ihp ihk =>
    exact .bind (ihp fun _ _ r ⟨b, j, hs, hr⟩ => ⟨b, j, hs, hK b j r hr⟩)
      fun _ _ _ hp => ihk _ _ _ hp hK
  | orElse _ success _ committed ihp ihq =>
    exact .orElse (ihp hK)
      (fun _ _ _ hp r ⟨b, k, hq, hr⟩ => ⟨b, k, success _ _ _ hp b k hq (hK b k r hr), hr⟩)
      (fun _ hp => ihq _ hp hK)
      fun _ hp r ⟨b, k, hq, hr⟩ => committed _ hp b k hq (hK b k r hr)
  | quiet _ ih => exact .quiet (ih hK)
  | label _ ih => exact .label (ih hK)
  | rule _ ih => exact .rule (ih hK)

/-! ## A map after a choice -/

/-- `map f t`. -/
def Term.map (f : A → B) (t : Term T N A) : Term T N B := .bind t fun a => .pure (f a)

/-- To observe `map f t` is to observe `t` through `f`. -/
theorem Preserves.map_iff {f : A → B} {K : Observation B R} (hi : i ≤ w.size) :
    Preserves g w (t.map f) i K ↔ Preserves g w t i fun a j => K (f a) j := by
  have h a j (hs : Spec g t w i a j) (r : R) :
      Observation.before g w (fun a => .pure (f a)) K a j r ↔ K (f a) j r := by
    constructor
    · rintro ⟨_, _, h, hr⟩
      obtain ⟨rfl, rfl, -⟩ := Spec.pure_iff.mp h
      exact hr
    · exact fun hr => ⟨_, _, Spec.pure_iff.mpr ⟨rfl, rfl, hs.bounds.2⟩, hr⟩
  constructor
  · intro ht
    cases ht with
    | bind ht _ => exact ht.congr hi fun a j hs r => (h a j hs r).symm
  · exact fun ht => .bind (ht.congr hi h) fun _ _ _ _ => .pure ..

/-- **A choice whose value is ignored**, `map (fun _ => ()) (p ⊕ q)`. The values of `p` and `q` may
differ. What still matters is where they stop, because this decides how the rest is read. Call `k` an
observable position if `K () k r` for some `r`. The last three hypotheses each concern one outcome
of `p`:

- success: `p` can also stop at every observable position where `q` can.
- recoverable: `q` runs, so it must satisfy the condition itself.
- committed: `q` cannot stop at an observable position.

`ignored_position_needed` shows that the hypothesis on success cannot be dropped. -/
theorem Preserves.map_ignore {p q : Term T N A} {K : Observation Unit R} (hi : i ≤ w.size)
    (hp : Preserves g w p i fun _ j => K () j)
    (success : ∀ log a j, Returns g p w i (log, .success a j) →
      ∀ b k, Spec g q w i b k → (∃ r, K () k r) → ∃ c, Spec g p w i c k)
    (recoverable : ∀ log, Returns g p w i (log, .recoverable) →
      Preserves g w q i fun _ j => K () j)
    (committed : ∀ log, Returns g p w i (log, .committed) →
      ∀ b k, Spec g q w i b k → ¬ ∃ r, K () k r) :
    Preserves g w (.map (fun _ => ()) (.orElse p q)) i K := by
  refine (map_iff hi).mpr (.orElse hp ?_ recoverable ?_)
  · rintro log a j h r ⟨b, k, hs, hr⟩
    obtain ⟨c, hc⟩ := success log a j h b k hs ⟨r, hr⟩
    exact ⟨c, k, hc, hr⟩
  · rintro log h r ⟨b, k, hs, hr⟩
    exact committed log h b k hs ⟨r, hr⟩

/-! ## Examples and counterexamples -/

section Examples

/-- `map (fun _ => ()) (pure a ⊕ pure b)` satisfies the condition for every observation,
also if `a` and `b` differ. -/
theorem ignored_value (a b : A) (hi : i ≤ w.size) (K : Observation Unit R) :
    Preserves g w (.map (fun _ => ()) (.orElse (.pure a) (.pure b))) i K := by
  refine .map_ignore hi (.pure ..) (fun _ _ _ _ c k hs _ => ?_) (fun _ _ => .pure ..)
    fun _ ⟨_, h⟩ => by simp [run, runWith] at h
  obtain ⟨-, rfl, hk⟩ := Spec.pure_iff.mp hs
  exact ⟨a, Spec.pure_iff.mpr ⟨rfl, rfl, hk⟩⟩

/-- If `p` and `q` stop at different positions, ignoring the value is not enough. In
`map (fun _ => ()) (pure () ⊕ item >>= fun _ => pure ())`, each side satisfies the condition for
every observation, and both return `()`. But the whole term does not even recognize "x". -/
theorem ignored_position_needed :
    ∃ (p q : Term Char NoRule Unit) (w : Array Char),
      (∀ (R : Type) (K : Observation Unit R),
        Preserves noRules w p 0 K ∧ Preserves noRules w q 0 K) ∧
      ¬ Recognizes noRules w (.map (fun _ => ()) (.orElse p q)) 0 (.all w) := by
  refine ⟨.pure (), .bind .item fun _ => .pure (), #['x'],
    fun R K => ⟨.pure .., .bind (.item ..) fun _ _ _ _ => .pure ..⟩, fun h => ?_⟩
  obtain ⟨_, _, hf, hj⟩ := h ⟨(), 1, Spec.bind_iff.mpr ⟨(), 1, Spec.orElse_iff.mpr (.inr
    (Spec.bind_iff.mpr ⟨'x', 1, Spec.item_iff.mpr ⟨rfl, rfl⟩, Spec.pure_iff.mpr
      ⟨rfl, rfl, Nat.le_refl _⟩⟩)), Spec.pure_iff.mpr ⟨rfl, rfl, Nat.le_refl _⟩⟩, rfl⟩
  have := hf.unique (a := ()) (k := 0) ⟨none, 0, rfl⟩
  cases hj
  simp at this

private theorem Lossless.left_of_bind {p : Term T N A} {k : A → Term T N B} {D : Needed B}
    (h : Lossless g w (.bind p k) i D) : Lossless g w p i (.before g w k D) := by
  cases h with
  | bind hp _ => exact hp

/-- `Preserves` is strictly weaker than `Lossless`: the term of `lossless_not_necessary`,
`(pure 0 ⊕ pure 1) >>= fun _ => pure 5`, satisfies it for every observation. -/
theorem preserves_not_lossless :
    ∃ (t : Term Char NoRule Nat) (w : Array Char),
      (∀ (R : Type) (K : Observation Nat R), Preserves noRules w t 0 K) ∧
      ¬ Lossless noRules w t 0 (.all w) := by
  refine ⟨.bind (.orElse (.pure 0) (.pure 1)) fun _ => .pure 5, #[], fun R K => ?_, fun h => ?_⟩
  · refine .bind (.orElse (.pure ..) (fun _ _ _ _ r ⟨_, k, hs, hr⟩ => ?_) (fun _ _ => .pure ..)
      fun _ ⟨_, h⟩ => by simp [run, runWith] at h) fun _ _ _ _ => .pure ..
    obtain ⟨-, rfl, hk⟩ := Spec.pure_iff.mp hs
    exact ⟨0, 0, Spec.pure_iff.mpr ⟨rfl, rfl, hk⟩, hr⟩
  · have pure5 : Spec noRules (T := Char) (.pure 5) #[] 0 5 0 := ⟨0, rfl, rfl, Nat.le_refl _⟩
    have := h.left_of_bind.unique (a := 0) (b := 1) (j := 0) (k := 0)
      (Spec.orElse_iff.mpr (.inl ⟨0, rfl, rfl, Nat.le_refl _⟩)) ⟨5, 0, pure5, rfl⟩
      (Spec.orElse_iff.mpr (.inr ⟨0, rfl, rfl, Nat.le_refl _⟩)) ⟨5, 0, pure5, rfl⟩
    simp at this

private theorem Preserves.left {p q : Term T N A} {K : Observation A R}
    (h : Preserves g w (.orElse p q) i K) : Preserves g w p i K := by
  cases h with
  | orElse hp _ _ _ => exact hp

/-- **The condition is not necessary**, not even to recognize. In `p ⊕ pure ()` with
`p = (pure false ⊕ pure true) >>= fun b => if b then pure () else empty`, the choice inside `p`
discards `true`, the only value that leads on. So `p` fails although `Spec` lets it succeed. But the
failure is recoverable, and `pure ()` then returns the same result. -/
theorem preserves_not_necessary :
    ∃ (t : Term Char NoRule Unit) (w : Array Char),
      (∀ a j, Finds noRules t w 0 a j ↔ Spec noRules t w 0 a j) ∧
      ¬ Preserves noRules w t 0 (Needed.all w).reached := by
  let p : Term Char NoRule Unit :=
    .bind (.orElse (.pure false) (.pure true)) fun b => if b then .pure () else .empty
  have hs : Spec noRules p #[] 0 () 0 := Spec.bind_iff.mpr ⟨true, 0,
    Spec.orElse_iff.mpr (.inr (Spec.pure_iff.mpr ⟨rfl, rfl, Nat.le_refl _⟩)),
    Spec.pure_iff.mpr ⟨rfl, rfl, Nat.le_refl _⟩⟩
  refine ⟨.orElse p (.pure ()), #[], fun a j => ⟨Finds.spec (Nat.le_refl _), fun h => ?_⟩,
    fun h => ?_⟩
  · obtain rfl : j = 0 := by simpa using h.bounds.2
    exact ⟨_, 0, rfl⟩
  · obtain ⟨_, _, ⟨_, hf⟩, -⟩ := h.left.complete () ⟨(), 0, hs, rfl⟩
    simpa using hf.unique (y := (none, .recoverable)) ⟨0, rfl⟩

end Examples

end Sectio
