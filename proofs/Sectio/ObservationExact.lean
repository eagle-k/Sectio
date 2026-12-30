import Sectio.Observation

/-!
# An exact condition for what is observed

`Preserves` is sufficient for completeness, but not necessary, because it does not allow `p ⊕ q` to
make up for a loss inside `p` by running `q`. This is the only gap. `Retains` differs from
`Preserves` only in the case where `p` fails recoverably: `p` may have lost something there, as long
as it can be observed from `q`.

`Retains g w t i K` is necessary and sufficient for the parser to return and to be complete for `K`
(`retains_iff`). So it does not make completeness easier to decide, but it shows which choices have
to be looked at. To establish completeness, `Preserves` or `Lossless` is usually easier to use,
because `Retains` needs what `Spec` allows for `p` even after `p` has failed recoverably.
-/

namespace Sectio

variable {T : Type} {N : Type → Type} {A R : Type}

/-- `Retains g w t i K`: the parser of `t` returns at `i`, and at every choice that decides its
outcome, nothing that can be observed through `K` is lost in the end. For a choice `p ⊕ q`:

- success: whatever can be observed from `q` can be observed from `p`.
- recoverable: whatever can be observed from `p` can be observed from `q`. Nothing else is asked
  of `p`.
- committed: nothing can be observed from `q`. -/
inductive Retains (g : Grammar T N) (w : Array T) :
    {A : Type} → Term T N A → Nat → Observation A R → Prop where
  | pure {A : Type} (a : A) (i : Nat) (K : Observation A R) : Retains g w (.pure a) i K
  | empty {A : Type} (i : Nat) (K : Observation A R) : Retains g w .empty i K
  | abort {A : Type} (i : Nat) (K : Observation A R) : Retains g w .abort i K
  | expected {A : Type} (l : Label) (i : Nat) (K : Observation A R) :
      Retains g w (.expected l) i K
  | item (i : Nat) (K : Observation T R) : Retains g w .item i K
  | position (i : Nat) (K : Observation Nat R) : Retains g w .position i K
  | bind {A B : Type} {p : Term T N A} {k : A → Term T N B} {i : Nat} {K : Observation B R}
      (hp : Retains g w p i (.before g w k K))
      (hk : ∀ log a m, Returns g p w i (log, .success a m) → Retains g w (k a) m K) :
      Retains g w (.bind p k) i K
  | success {A : Type} {p q : Term T N A} {i j : Nat} {K : Observation A R} {log : Log} {a : A}
      (hr : Returns g p w i (log, .success a j)) (hp : Retains g w p i K)
      (h : ∀ r, Observable g w q i K r → Observable g w p i K r) : Retains g w (.orElse p q) i K
  | recoverable {A : Type} {p q : Term T N A} {i : Nat} {K : Observation A R} {log : Log}
      (hr : Returns g p w i (log, .recoverable)) (hq : Retains g w q i K)
      (h : ∀ r, Observable g w p i K r → Observable g w q i K r) : Retains g w (.orElse p q) i K
  | committed {A : Type} {p q : Term T N A} {i : Nat} {K : Observation A R} {log : Log}
      (hr : Returns g p w i (log, .committed)) (hp : Retains g w p i K)
      (h : ∀ r, ¬ Observable g w q i K r) : Retains g w (.orElse p q) i K
  | quiet {A : Type} {p : Term T N A} {i : Nat} {K : Observation A R}
      (hp : Retains g w p i K) : Retains g w (.quiet p) i K
  | label {A : Type} {l : Label} {p : Term T N A} {i : Nat} {K : Observation A R}
      (hp : Retains g w p i K) : Retains g w (.label l p) i K
  | rule {A : Type} {r : N A} {i : Nat} {K : Observation A R}
      (hr : Retains g w (g A r) i K) : Retains g w (.rule r) i K

variable {g : Grammar T N} {w : Array T} {t : Term T N A} {i : Nat} {K : Observation A R}

/-! ## The condition is sufficient -/

theorem Retains.decides (h : Retains g w t i K) :
    ∃ log o, Returns g t w i (log, o) ∧
      ∀ r, Observable g w t i K r → ∃ a j, o = .success a j ∧ K a j r := by
  induction h with
  | pure a i K => exact (Preserves.pure a i K).decides
  | empty i K => exact (Preserves.empty i K).decides
  | abort i K => exact (Preserves.abort i K).decides
  | expected l i K => exact (Preserves.expected l i K).decides
  | item i K => exact (Preserves.item i K).decides
  | position i K => exact (Preserves.position i K).decides
  | bind _ _ ihp ihk =>
    obtain ⟨log, o, hp, dp⟩ := ihp
    cases o with
    | success a m =>
      obtain ⟨log', o, hk, dk⟩ := ihk _ _ _ hp
      refine ⟨_, o, hp.bind_success hk, fun r h => ?_⟩
      obtain ⟨_, _, e, hr⟩ := dp r (Observable.bind_iff.mp h)
      cases e
      exact dk r hr
    | recoverable =>
      exact ⟨_, _, hp.bind_recoverable _, fun r h => by
        obtain ⟨_, _, e, -⟩ := dp r (Observable.bind_iff.mp h); cases e⟩
    | committed =>
      exact ⟨_, _, hp.bind_committed _, fun r h => by
        obtain ⟨_, _, e, -⟩ := dp r (Observable.bind_iff.mp h); cases e⟩
  | success hr _ h ih =>
    obtain ⟨log, o, hp, dp⟩ := ih
    cases hr.unique hp
    exact ⟨_, _, hr.orElse_success _, fun r hh =>
      dp r ((Observable.orElse_iff.mp hh).elim id (h r))⟩
  | recoverable hr _ h ih =>
    obtain ⟨log, o, hq, dq⟩ := ih
    exact ⟨_, _, hr.orElse_recoverable hq, fun r hh =>
      dq r ((Observable.orElse_iff.mp hh).elim (h r) id)⟩
  | committed hr _ h ih =>
    obtain ⟨log, o, hp, dp⟩ := ih
    cases hr.unique hp
    exact ⟨_, _, hr.orElse_committed _, fun r hh =>
      dp r ((Observable.orElse_iff.mp hh).elim id fun x => (h r x).elim)⟩
  | quiet _ ih => obtain ⟨log, o, hp, dp⟩ := ih; exact ⟨_, o, hp.quiet, dp⟩
  | label _ ih =>
    obtain ⟨log, o, hp, dp⟩ := ih
    obtain ⟨log', hp⟩ := hp.label _
    exact ⟨log', o, hp, dp⟩
  | rule _ ih =>
    obtain ⟨log, o, hp, dp⟩ := ih
    exact ⟨log, o, (Returns.rule_iff ..).mpr hp,
      fun r ⟨b, k, h, hr⟩ => dp r ⟨b, k, (Spec.rule_iff ..).mp h, hr⟩⟩

/-! ## The condition is necessary -/

/-- The step for one term, given the statement for the rules. -/
private theorem retains_step (n : Nat)
    (hrule : ∀ {A : Type} (r : N A) {i : Nat}, i ≤ w.size → ∀ {K : Observation A R} {x},
      run g n (.rule r) w i = some x → ObservationComplete g w (.rule r) i K →
        Retains g w (.rule r) i K)
    {A : Type} (t : Term T N A) : ∀ {i : Nat}, i ≤ w.size → ∀ {K : Observation A R} {x},
      run g n t w i = some x → ObservationComplete g w t i K → Retains g w t i K := by
  induction t with
  | pure => intros; exact .pure ..
  | empty => intros; exact .empty ..
  | abort => intros; exact .abort ..
  | expected => intros; exact .expected ..
  | item => intros; exact .item ..
  | position => intros; exact .position ..
  | bind p k ihp ihk =>
    intro i hi K x hx hc
    have back : ∀ r, Observable g w p i (.before g w k K) r → ∃ a m, Finds g p w i a m ∧
        ∃ b j, Finds g (k a) w m b j ∧ K b j r := by
      intro r h
      obtain ⟨b, j, hf, hK⟩ := hc r (Observable.bind_iff.mpr h)
      obtain ⟨a, m, h1, h2⟩ := Finds.bind_iff.mp hf
      exact ⟨a, m, h1, b, j, h2, hK⟩
    cases hp : run g n p w i with
    | none => simp only [run] at hx hp; simp [runWith, hp] at hx
    | some y =>
      refine .bind (ihp hi hp fun r h => ?_) fun log a m ha => ?_
      · obtain ⟨a, m, h1, b, j, h2, hK⟩ := back r h
        exact ⟨a, m, h1, b, j, h2.spec (h1.spec hi).bounds.2, hK⟩
      · cases (show Returns g p w i _ from ⟨_, hp⟩).unique ha
        cases hk : run g n (k a) w m with
        | none => simp only [run] at hx hp hk; simp [runWith, hp, hk] at hx
        | some z =>
          refine ihk a (ha.bounds hi).2 hk fun r h => ?_
          obtain ⟨a', m', h1, b, j, h2, hK⟩ := back r ⟨a, m, soundness hi ha, h⟩
          obtain ⟨rfl, rfl⟩ := h1.unique ⟨_, ha⟩
          exact ⟨b, j, h2, hK⟩
  | orElse p q ihp ihq =>
    intro i hi K x hx hc
    cases hp : run g n p w i with
    | none => simp only [run] at hx hp; simp [runWith, hp] at hx
    | some y =>
      have hpr : Returns g p w i y := ⟨_, hp⟩
      obtain ⟨log, a | _ | _⟩ := y
      · have key : ∀ r, Observable g w (.orElse p q) i K r →
            ∃ a j, Finds g p w i a j ∧ K a j r := by
          intro r h
          obtain ⟨a, j, ⟨_, hf⟩, hK⟩ := hc r h
          cases hf.unique (hpr.orElse_success q)
          exact ⟨_, _, ⟨_, hpr⟩, hK⟩
        refine .success hpr
          (ihp hi hp fun r h => key r (Observable.orElse_iff.mpr (.inl h))) fun r h => ?_
        obtain ⟨a, j, hf, hK⟩ := key r (Observable.orElse_iff.mpr (.inr h))
        exact ⟨a, j, hf.spec hi, hK⟩
      · cases hq : run g n q w i with
        | none => simp only [run] at hx hp hq; simp [runWith, hp, hq] at hx
        | some z =>
          obtain ⟨log', o⟩ := z
          have hqr : Returns g q w i (log', o) := ⟨_, hq⟩
          have key : ∀ r, Observable g w (.orElse p q) i K r →
              ∃ a j, Finds g q w i a j ∧ K a j r := by
            intro r h
            obtain ⟨a, j, ⟨_, hf⟩, hK⟩ := hc r h
            cases hf.unique (hpr.orElse_recoverable hqr)
            exact ⟨_, _, ⟨_, hqr⟩, hK⟩
          refine .recoverable hpr
            (ihq hi hq fun r h => key r (Observable.orElse_iff.mpr (.inr h))) fun r h => ?_
          obtain ⟨a, j, hf, hK⟩ := key r (Observable.orElse_iff.mpr (.inl h))
          exact ⟨a, j, hf.spec hi, hK⟩
      · have key : ∀ r, ¬ Observable g w (.orElse p q) i K r := by
          intro r h
          obtain ⟨a, j, ⟨_, hf⟩, hK⟩ := hc r h
          cases hf.unique (hpr.orElse_committed q)
        exact .committed hpr
          (ihp hi hp fun r h => (key r (Observable.orElse_iff.mpr (.inl h))).elim)
          fun r h => key r (Observable.orElse_iff.mpr (.inr h))
  | quiet p ih =>
    intro i hi K x hx hc
    cases hp : run g n p w i with
    | none => simp only [run] at hx hp; simp [runWith, hp] at hx
    | some y =>
      refine .quiet (ih hi hp fun r h => ?_)
      obtain ⟨a, j, ⟨_, hf⟩, hK⟩ := hc r h
      obtain ⟨l, o⟩ := y
      have hpr : Returns g p w i (l, o) := ⟨_, hp⟩
      cases hf.unique hpr.quiet
      exact ⟨a, j, ⟨_, hpr⟩, hK⟩
  | label l p ih =>
    intro i hi K x hx hc
    cases hp : run g n p w i with
    | none => simp only [run] at hx hp; simp [runWith, hp] at hx
    | some y =>
      refine .label (ih hi hp fun r h => ?_)
      obtain ⟨a, j, ⟨_, hf⟩, hK⟩ := hc r h
      obtain ⟨l', o⟩ := y
      have hpr : Returns g p w i (l', o) := ⟨_, hp⟩
      obtain ⟨_, h2⟩ := hpr.label l
      cases hf.unique h2
      exact ⟨a, j, ⟨_, hpr⟩, hK⟩
  | rule r => exact hrule r

private theorem retains_of_run (n : Nat) {A : Type} (t : Term T N A) {i : Nat} (hi : i ≤ w.size)
    {K : Observation A R} {x : Log × Outcome A} (hx : run g n t w i = some x)
    (hc : ObservationComplete g w t i K) : Retains g w t i K := by
  induction n generalizing A i with
  | zero =>
    exact retains_step 0 (fun _ _ _ _ _ hx _ => by simp [run, runWith, runRules] at hx) t hi hx hc
  | succ n ih =>
    refine retains_step (n + 1) (fun r _ hi _ _ hx hc => ?_) t hi hx hc
    refine .rule (ih _ hi hx fun s ⟨a, j, hs, hK⟩ => ?_)
    obtain ⟨a, j, ⟨l, hf⟩, hK⟩ := hc s ⟨a, j, (Spec.rule_iff ..).mpr hs, hK⟩
    exact ⟨a, j, ⟨l, (Returns.rule_iff ..).mp hf⟩, hK⟩

/-- **The condition is exact.** `Retains` holds if and only if the parser returns and is complete
for what is observed. -/
theorem retains_iff (hi : i ≤ w.size) :
    Retains g w t i K ↔ (∃ x, Returns g t w i x) ∧ ObservationComplete g w t i K := by
  constructor
  · intro h
    obtain ⟨log, o, hr, d⟩ := h.decides
    refine ⟨⟨_, hr⟩, fun r h => ?_⟩
    obtain ⟨a, j, rfl, hK⟩ := d r h
    exact ⟨a, j, ⟨_, hr⟩, hK⟩
  · rintro ⟨⟨x, n, hx⟩, hc⟩
    exact retains_of_run n t hi hx hc

/-- `Preserves` implies `Retains`. The converse is false (`preserves_not_necessary`). -/
theorem Preserves.retains (h : Preserves g w t i K) (hi : i ≤ w.size) : Retains g w t i K := by
  obtain ⟨log, o, hr, -⟩ := h.decides
  exact (retains_iff hi).mpr ⟨⟨_, hr⟩, h.complete⟩

/-! ## Two kinds of completeness -/

/-- For the value and the position of the needed results, the condition is exact for
`ResultComplete`. -/
theorem retains_result_iff {C : Needed A} (hi : i ≤ w.size) :
    Retains g w t i C.result ↔ (∃ x, Returns g t w i x) ∧ ResultComplete g w t i C :=
  (retains_iff hi).trans (and_congr_right' resultObservation_iff)

/-- If only reaching a needed result is observed, the condition is exact for `Recognizes`. -/
theorem retains_reached_iff {C : Needed A} (hi : i ≤ w.size) :
    Retains g w t i C.reached ↔ (∃ x, Returns g t w i x) ∧ Recognizes g w t i C :=
  (retains_iff hi).trans (and_congr_right' reachedObservation_iff)

end Sectio
