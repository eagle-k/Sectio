import Sectio.Count
import Sectio.SpecLaws

/-!
# Repetition until a terminator

`manyTill p q` repeats `p` until `q` succeeds. It tries `q` before each repetition.

- The parser returns exactly if it does at the positions that it reaches (`manyTill_returns_iff`).
- A model of the loop in F# agrees with the recursive definition `Term.manyTillBody`
  (`manyTillLoop_iff`).
- `manyTill p q` has the same outcomes as `many (not q >>= fun _ => p)` followed by `q`, but its
  log may contain more (`Laws.manyTill_eq_many`, `Laws.not_manyTill_eq_many_log`).
- The relation does not know that `q` has to fail before each repetition (`Spec.manyTill_iff`).
  So completeness needs a condition: once `q` has succeeded, going on with `p` must not lead to
  a needed result (`Lossless.manyTill`).
-/

namespace Sectio

open Term

variable {T : Type} {N : Type → Type} {A B : Type} {g : Grammar T N} {w : Array T}

/-! ## The parser, iteration by iteration -/

/-- Adds `x` in front of the results. -/
def Outcome.cons (x : A) : Outcome (List A) → Outcome (List A)
  | .success xs j => .success (x :: xs) j
  | .recoverable => .recoverable
  | .committed => .committed

/-- The finite runs of `manyTill p q`: what it returns at `i`, iteration by iteration.
`Returns.manyTill_iff` shows that this is the parser of the recursive definition. -/
inductive ManyTill (g : Grammar T N) (p : Term T N A) (q : Term T N B) (w : Array T) :
    Nat → Log → Outcome (List A) → Prop where
  | stop {i j : Nat} {log : Log} {b : B} (hq : Returns g q w i (log, .success b j)) :
      ManyTill g p q w i log (.success [] j)
  | stop_committed {i : Nat} {log : Log} (hq : Returns g q w i (log, .committed)) :
      ManyTill g p q w i log .committed
  | next {i j : Nat} {log₁ log₂ log₃ : Log} {x : A} {o : Outcome (List A)}
      (hq : Returns g q w i (log₁, .recoverable)) (hp : Returns g p w i (log₂, .success x j))
      (h : ManyTill g p q w j log₃ o) :
      ManyTill g p q w i (log₁.join (log₂.join log₃)) (o.cons x)
  | recoverable {i : Nat} {log₁ log₂ : Log} (hq : Returns g q w i (log₁, .recoverable))
      (hp : Returns g p w i (log₂, .recoverable)) :
      ManyTill g p q w i (log₁.join log₂) .recoverable
  | committed {i : Nat} {log₁ log₂ : Log} (hq : Returns g q w i (log₁, .recoverable))
      (hp : Returns g p w i (log₂, .committed)) :
      ManyTill g p q w i (log₁.join log₂) .committed

variable {p : Term T N A} {q : Term T N B} {r : N (List A)}

theorem Returns.manyTill_iff (hr : g _ r = .manyTillBody p q (.rule r)) {i : Nat} {log : Log}
    {o : Outcome (List A)} : Returns g (.rule r) w i (log, o) ↔ ManyTill g p q w i log o := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing i log o with
    | zero => simp [run, runWith, runRules] at h
    | succ n ih =>
      simp only [run, runWith, runRules, hr, manyTillBody, someOf] at h ih
      rcases hq : runWith (runRules g n) q w i with _ | ⟨log₁, ⟨b, j⟩ | _ | _⟩ <;>
        simp only [hq] at h
      · simp at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; exact .stop ⟨n, hq⟩
      · rcases hp : runWith (runRules g n) p w i with _ | ⟨log₂, ⟨x, j⟩ | _ | _⟩ <;>
          simp only [hp] at h
        · simp at h
        · rcases hm : runRules g n _ r w j with _ | ⟨log₃, ⟨xs, k⟩ | _ | _⟩ <;> simp [hm] at h <;>
            (obtain ⟨rfl, rfl⟩ := h; exact .next ⟨n, hq⟩ ⟨n, hp⟩ (ih hm))
        · simp at h; obtain ⟨rfl, rfl⟩ := h; exact .recoverable ⟨n, hq⟩ ⟨n, hp⟩
        · simp at h; obtain ⟨rfl, rfl⟩ := h; exact .committed ⟨n, hq⟩ ⟨n, hp⟩
      · simp at h; obtain ⟨rfl, rfl⟩ := h; exact .stop_committed ⟨n, hq⟩
  · intro h
    have pure {C : Type} (c : C) (k : Nat) : Returns g (.pure c) w k (none, .success c k) :=
      ⟨0, rfl⟩
    rw [Returns.rule_iff, hr]
    induction h with
    | stop hq =>
      simpa [manyTillBody] using
        (hq.bind_success (k := fun _ => .pure []) (pure [] _)).orElse_success _
    | stop_committed hq => exact (hq.bind_committed _).orElse_committed _
    | next hq hp _ ih =>
      refine (hq.bind_recoverable _).orElse_recoverable (hp.bind_success ?_)
      rw [← hr, ← Returns.rule_iff] at ih
      rename_i o _
      cases o with
      | success =>
        simpa [Outcome.cons] using
          ih.bind_success (k := fun xs => .pure (_ :: xs)) (pure (_ :: _) _)
      | recoverable => exact ih.bind_recoverable _
      | committed => exact ih.bind_committed _
    | recoverable hq hp =>
      exact (hq.bind_recoverable _).orElse_recoverable (hp.bind_recoverable _)
    | committed hq hp =>
      exact (hq.bind_recoverable _).orElse_recoverable (hp.bind_committed _)

/-! ## Termination -/

/-- `manyTill p q`, started at `i`, starts an iteration at `k`. -/
inductive ManyTill.Reaches (g : Grammar T N) (p : Term T N A) (q : Term T N B) (w : Array T)
    (i : Nat) : Nat → Prop where
  | start : Reaches g p q w i i
  | next {k m : Nat} {log₁ log₂ : Log} {x : A} (h : Reaches g p q w i k)
      (hq : Returns g q w k (log₁, .recoverable)) (hp : Returns g p w k (log₂, .success x m)) :
      Reaches g p q w i m

theorem ManyTill.Reaches.bounds {i k : Nat} (hi : i ≤ w.size) (h : Reaches g p q w i k) :
    i ≤ k ∧ k ≤ w.size := by
  induction h with
  | start => exact ⟨Nat.le_refl i, hi⟩
  | next _ _ hp ih => have := hp.bounds ih.2; omega

theorem ManyTill.Reaches.head {i m k : Nat} {log₁ log₂ : Log} {x : A}
    (hq : Returns g q w i (log₁, .recoverable)) (hp : Returns g p w i (log₂, .success x m))
    (h : Reaches g p q w m k) : Reaches g p q w i k := by
  induction h with
  | start => exact .next .start hq hp
  | next _ hq hp ih => exact .next ih hq hp

/-- What an iteration at `k` needs in order not to diverge: `q` returns, and if it fails
recoverably, `p` returns and does not succeed without consuming input. -/
structure ManyTill.Progress (g : Grammar T N) (p : Term T N A) (q : Term T N B) (w : Array T)
    (k : Nat) : Prop where
  finish_returns : ∃ x, Returns g q w k x
  returns : ∀ log, Returns g q w k (log, .recoverable) → ∃ x, Returns g p w k x
  consumes : ∀ log, Returns g q w k (log, .recoverable) →
    ∀ log' a, ¬ Returns g p w k (log', .success a k)

/-- If `q` fails recoverably at `i` and `p` succeeds there without consuming input,
`manyTill p q` diverges at `i`. -/
theorem manyTill_diverges (hr : g _ r = .manyTillBody p q (.rule r)) {i : Nat} {log log' : Log}
    {a : A} (hq : Returns g q w i (log, .recoverable))
    (hp : Returns g p w i (log', .success a i)) (x) : ¬ Returns g (.rule r) w i x := by
  obtain ⟨log₀, o⟩ := x
  rw [Returns.manyTill_iff hr]
  intro h
  induction h with
  | stop hq' => simpa using hq.unique hq'
  | stop_committed hq' => simpa using hq.unique hq'
  | next _ hp' _ ih =>
    have := hp.unique hp'
    simp only [Prod.mk.injEq, Outcome.success.injEq] at this
    obtain ⟨-, -, rfl⟩ := this
    exact ih hq hp
  | recoverable _ hp' => simpa using hp.unique hp'
  | committed _ hp' => simpa using hp.unique hp'

/-- **Termination of `manyTill`, exactly.** It returns if and only if every iteration that it
starts makes progress. So this condition is both sufficient and necessary. -/
theorem manyTill_returns_iff (hr : g _ r = .manyTillBody p q (.rule r)) {i : Nat}
    (hi : i ≤ w.size) :
    (∃ x, Returns g (.rule r) w i x) ↔
      ∀ k, ManyTill.Reaches g p q w i k → ManyTill.Progress g p q w k := by
  constructor
  · rintro ⟨⟨log, o⟩, h⟩ k hk
    -- Every iteration that is reached returns, too.
    have hk : ∃ log o, ManyTill g p q w k log o := by
      induction hk with
      | start => exact ⟨_, _, (Returns.manyTill_iff hr).mp h⟩
      | next _ hq hp ih =>
        obtain ⟨_, _, h⟩ := ih
        cases h with
        | stop hq' => simpa using hq.unique hq'
        | stop_committed hq' => simpa using hq.unique hq'
        | next _ hp' h =>
          have := hp.unique hp'
          simp only [Prod.mk.injEq, Outcome.success.injEq] at this
          obtain ⟨-, -, rfl⟩ := this
          exact ⟨_, _, h⟩
        | recoverable _ hp' => simpa using hp.unique hp'
        | committed _ hp' => simpa using hp.unique hp'
    obtain ⟨_, _, h⟩ := hk
    refine ⟨?_, fun _ hq => ?_, fun _ hq _ _ hp =>
      manyTill_diverges hr hq hp _ ((Returns.manyTill_iff hr).mpr h)⟩
    · cases h <;> exact ⟨_, ‹Returns g q w k _›⟩
    · cases h with
      | stop hq' => simpa using hq.unique hq'
      | stop_committed hq' => simpa using hq.unique hq'
      | next _ hp _ => exact ⟨_, hp⟩
      | recoverable _ hp => exact ⟨_, hp⟩
      | committed _ hp => exact ⟨_, hp⟩
  · intro h
    simp only [Prod.exists, Returns.manyTill_iff hr]
    -- Every iteration leaves less input.
    induction hd : w.size - i using Nat.strongRecOn generalizing i with
    | ind d ih =>
      subst hd
      obtain ⟨⟨⟨log, ⟨b, j⟩ | _ | _⟩, hq⟩, hp, hne⟩ := h i .start
      · exact ⟨_, _, .stop hq⟩
      · obtain ⟨⟨log', ⟨a, m⟩ | _ | _⟩, hp⟩ := hp _ hq
        · have ⟨him, hm⟩ := hp.bounds hi
          have : i ≠ m := fun e => by subst e; exact hne _ hq _ a hp
          obtain ⟨_, _, h⟩ := ih (w.size - m) (by omega) hm (fun k hk => h k (.head hq hp hk)) rfl
          exact ⟨_, _, .next hq hp h⟩
        · exact ⟨_, _, .recoverable hq hp⟩
        · exact ⟨_, _, .committed hq hp⟩
      · exact ⟨_, _, .stop_committed hq⟩

/-- **Termination of `manyTill`.** It is enough that every position from `i` on makes progress.
This is not necessary, because `manyTill` may never reach some of them (see the examples). -/
theorem manyTill_terminates (hr : g _ r = .manyTillBody p q (.rule r)) {i : Nat}
    (hi : i ≤ w.size) (h : ∀ k, i ≤ k → k ≤ w.size → ManyTill.Progress g p q w k) :
    ∃ x, Returns g (.rule r) w i x :=
  (manyTill_returns_iff hr hi).mpr fun k hk =>
    have ⟨hik, hk⟩ := hk.bounds hi
    h k hik hk

/-! ## The loop -/

/-- What the loop of `Parser.manyTill` ends with: a result, or the exception `EmptyRepetition`. -/
inductive LoopResult (A : Type) where
  | returned (log : Log) (o : Outcome A)
  | emptyRepetition (i : Nat)

/-- A model of the loop of `Parser.manyTill` in F#, which keeps the results so far in reverse.
`none` means that it has not ended after `n` iterations, or that `p` or `q` has not returned. -/
def manyTillLoop (p : Parser T A) (q : Parser T B) (w : Array T) :
    Nat → List A → Log → Nat → Option (LoopResult (List A))
  | 0, _, _, _ => none
  | n + 1, acc, log, i =>
    match q w i with
    | none => none
    | some (log₁, .success _ j) => some (.returned (log.join log₁) (.success acc.reverse j))
    | some (log₁, .committed) => some (.returned (log.join log₁) .committed)
    | some (log₁, .recoverable) =>
      match p w i with
      | none => none
      | some (log₂, .success a j) =>
        if j = i then some (.emptyRepetition i)
        else manyTillLoop p q w n (a :: acc) ((log.join log₁).join log₂) j
      | some (log₂, .recoverable) => some (.returned ((log.join log₁).join log₂) .recoverable)
      | some (log₂, .committed) => some (.returned ((log.join log₁).join log₂) .committed)

/-- Adds the results so far, given in reverse. -/
private def Outcome.after (acc : List A) : Outcome (List A) → Outcome (List A)
  | .success xs j => .success (acc.reverse ++ xs) j
  | .recoverable => .recoverable
  | .committed => .committed

private theorem Outcome.after_cons (acc : List A) (x : A) (o : Outcome (List A)) :
    o.after (x :: acc) = (o.cons x).after acc := by
  cases o <;> simp [Outcome.after, Outcome.cons]

private theorem Outcome.after_nil (o : Outcome (List A)) : o.after [] = o := by
  cases o <;> simp [Outcome.after]

section Loop

variable {P : Parser T A} {Q : Parser T B}
  (hP : ∀ i x, P w i = some x ↔ Returns g p w i x)
  (hQ : ∀ i x, Q w i = some x ↔ Returns g q w i x)

include hP hQ

/-- **The loop agrees with the recursive definition.** `P` and `Q` are the parsers of `p` and `q`.
The loop returns a result exactly if the recursive definition does, with the same log. -/
theorem manyTillLoop_iff (hr : g _ r = .manyTillBody p q (.rule r)) {i : Nat} {log : Log}
    {o : Outcome (List A)} :
    (∃ n, manyTillLoop P Q w n [] none i = some (.returned log o)) ↔
      Returns g (.rule r) w i (log, o) := by
  rw [Returns.manyTill_iff hr]
  constructor
  · rintro ⟨n, h⟩
    suffices key : ∀ acc log₀ log i o, manyTillLoop P Q w n acc log₀ i = some (.returned log o) →
        ∃ log' o', ManyTill g p q w i log' o' ∧ log = log₀.join log' ∧ o = o'.after acc by
      obtain ⟨_, _, hm, rfl, rfl⟩ := key _ _ _ _ _ h
      simpa [Outcome.after_nil] using hm
    clear h
    induction n with
    | zero => intro _ _ _ _ _ h; simp [manyTillLoop] at h
    | succ n ih =>
      intro acc log₀ log i o h
      rcases hq : Q w i with _ | ⟨log₁, ⟨b, j⟩ | _ | _⟩ <;> simp only [manyTillLoop, hq] at h
      · simp at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, _, .stop ((hQ ..).mp hq), rfl, by simp [Outcome.after]⟩
      · rcases hp : P w i with _ | ⟨log₂, ⟨a, j⟩ | _ | _⟩ <;> simp only [hp] at h
        · simp at h
        · split at h
          · simp at h
          · obtain ⟨_, o', hm, rfl, rfl⟩ := ih _ _ _ _ _ h
            exact ⟨_, _, .next ((hQ ..).mp hq) ((hP ..).mp hp) hm, by simp [Log.join_assoc],
              Outcome.after_cons ..⟩
        · simp at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, _, .recoverable ((hQ ..).mp hq) ((hP ..).mp hp), Log.join_assoc .., rfl⟩
        · simp at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, _, .committed ((hQ ..).mp hq) ((hP ..).mp hp), Log.join_assoc .., rfl⟩
      · simp at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, _, .stop_committed ((hQ ..).mp hq), rfl, rfl⟩
  · intro h
    suffices h : ∀ acc log₀, ∃ n, manyTillLoop P Q w n acc log₀ i =
        some (.returned (log₀.join log) (o.after acc)) by
      simpa [Outcome.after_nil] using h [] none
    induction h with
    | stop hq =>
      exact fun _ _ => ⟨1, by simp [manyTillLoop, (hQ ..).mpr hq, Outcome.after]⟩
    | stop_committed hq =>
      exact fun _ _ => ⟨1, by simp [manyTillLoop, (hQ ..).mpr hq, Outcome.after]⟩
    | @next i j log₁ log₂ _ x _ hq hp h ih =>
      intro acc log₀
      obtain ⟨n, hn⟩ := ih (x :: acc) ((log₀.join log₁).join log₂)
      have hne : j ≠ i := by
        rintro rfl
        exact manyTill_diverges hr hq hp _ ((Returns.manyTill_iff hr).mpr h)
      refine ⟨n + 1, ?_⟩
      simp only [manyTillLoop, (hQ ..).mpr hq, (hP ..).mpr hp, hne, ite_false, hn,
        Outcome.after_cons]
      simp only [Log.join_assoc]
    | recoverable hq hp =>
      exact fun _ _ => ⟨1, by
        simp [manyTillLoop, (hQ ..).mpr hq, (hP ..).mpr hp, Outcome.after, Log.join_assoc]⟩
    | committed hq hp =>
      exact fun _ _ => ⟨1, by
        simp [manyTillLoop, (hQ ..).mpr hq, (hP ..).mpr hp, Outcome.after, Log.join_assoc]⟩

/-- **`EmptyRepetition` stands for divergence.** If the loop raises it,
the recursive definition diverges. -/
theorem manyTillLoop_emptyRepetition (hr : g _ r = .manyTillBody p q (.rule r)) {i k n : Nat}
    (h : manyTillLoop P Q w n [] none i = some (.emptyRepetition k)) (x) :
    ¬ Returns g (.rule r) w i x := by
  obtain ⟨log, o⟩ := x
  rw [Returns.manyTill_iff hr]
  intro hm
  suffices key : ∀ acc log₀ n, manyTillLoop P Q w n acc log₀ i ≠ some (.emptyRepetition k) from
    key _ _ _ h
  clear h
  induction hm with
  | stop hq => intro _ _ n; cases n <;> simp [manyTillLoop, (hQ ..).mpr hq]
  | stop_committed hq => intro _ _ n; cases n <;> simp [manyTillLoop, (hQ ..).mpr hq]
  | @next i j _ _ _ _ _ hq hp h ih =>
    have hne : j ≠ i := by
      rintro rfl
      exact manyTill_diverges hr hq hp _ ((Returns.manyTill_iff hr).mpr h)
    intro _ _ n
    cases n <;> simp [manyTillLoop, (hQ ..).mpr hq, (hP ..).mpr hp, hne, ih]
  | recoverable hq hp =>
    intro _ _ n; cases n <;> simp [manyTillLoop, (hQ ..).mpr hq, (hP ..).mpr hp]
  | committed hq hp =>
    intro _ _ n; cases n <;> simp [manyTillLoop, (hQ ..).mpr hq, (hP ..).mpr hp]

end Loop

/-! ## Results -/

/-- If `manyTill p q` succeeds with `n` results, then `count n p` succeeds with the same results,
and `q` succeeds after them. The converse fails, because `q` may succeed earlier. -/
theorem Returns.manyTill_success (hr : g _ r = .manyTillBody p q (.rule r)) {i j : Nat} {log : Log}
    {xs : List A} (h : Returns g (.rule r) w i (log, .success xs j)) :
    ∃ log₁ m log₂ b, Returns g (count xs.length p) w i (log₁, .success xs m) ∧
      Returns g q w m (log₂, .success b j) := by
  rw [Returns.manyTill_iff hr] at h
  generalize ho : Outcome.success xs j = o at h
  induction h generalizing xs with
  | stop hq => cases ho; exact ⟨_, _, _, _, ⟨0, rfl⟩, hq⟩
  | @next _ _ _ _ _ x o _ hp _ ih =>
    cases o <;> simp only [Outcome.cons, Outcome.success.injEq, reduceCtorEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    obtain ⟨_, m, _, b, hc, hq⟩ := ih rfl
    exact ⟨_, m, _, b, hp.bind_success (hc.bind_success (k := fun xs => .pure (x :: xs)) ⟨0, rfl⟩),
      hq⟩
  | _ => cases ho

/-- **The relation of `manyTill`**: any number of `p`, and then `q`.
That `q` fails before each `p` is not part of the relation. -/
theorem Spec.manyTill_iff (hr : g _ r = .manyTillBody p q (.rule r)) {i j : Nat} {xs : List A} :
    Spec g (.rule r) w i xs j ↔
      ∃ m b, Spec g (count xs.length p) w i xs m ∧ Spec g q w m b j := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing i xs with
    | zero => exact h.elim
    | succ n ih =>
      have h : specWith (specRules g n) (g _ r) w i xs j := h
      rw [hr] at h
      rcases h with ⟨b, m, hq, rfl, rfl, -⟩ | ⟨x, m, hx, ys, _, hys, rfl, rfl, -⟩
      · have hq : Spec g q w i b j := ⟨n, hq⟩
        have := hq.bounds
        exact ⟨i, b, Spec.count_zero_iff.mpr ⟨rfl, rfl, by omega⟩, hq⟩
      · obtain ⟨m', b, hc, hq⟩ := ih hys
        exact ⟨m', b, Spec.count_succ_iff.mpr ⟨x, ys, m, rfl, ⟨n, hx⟩, hc⟩, hq⟩
  · rintro ⟨m, b, hc, hq⟩
    induction xs generalizing i with
    | nil =>
      obtain ⟨-, rfl, -⟩ := Spec.count_zero_iff.mp hc
      rw [Spec.rule_iff, hr]
      exact Spec.orElse_iff.mpr
        (.inl (Spec.bind_iff.mpr ⟨b, j, hq, Spec.pure_iff.mpr ⟨rfl, rfl, hq.bounds.2⟩⟩))
    | cons x xs ih =>
      obtain ⟨_, _, k, h, hx, hc⟩ := Spec.count_succ_iff.mp hc
      cases h
      have hm := ih hc
      rw [Spec.rule_iff, hr]
      exact Spec.orElse_iff.mpr (.inr (Spec.bind_iff.mpr ⟨x, k, hx,
        Spec.bind_iff.mpr ⟨xs, j, hm, Spec.pure_iff.mpr ⟨rfl, rfl, hm.bounds.2⟩⟩⟩))

/-- The relation of `many`: any number of `p`. -/
theorem Spec.many_iff {r : N (List A)} (hr : g _ r = .manyBody p (.rule r)) {i j : Nat}
    {xs : List A} : Spec g (.rule r) w i xs j ↔ Spec g (count xs.length p) w i xs j := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing i xs with
    | zero => exact h.elim
    | succ n ih =>
      have h : specWith (specRules g n) (g _ r) w i xs j := h
      rw [hr] at h
      rcases h with ⟨x, m, hx, ys, _, hys, rfl, rfl, -⟩ | ⟨rfl, rfl, hi⟩
      · exact Spec.count_succ_iff.mpr ⟨x, ys, m, rfl, ⟨n, hx⟩, ih hys⟩
      · exact Spec.count_zero_iff.mpr ⟨rfl, rfl, hi⟩
  · intro hc
    induction xs generalizing i with
    | nil =>
      rw [Spec.rule_iff, hr]
      exact Spec.orElse_iff.mpr (.inr (Spec.pure_iff.mpr (Spec.count_zero_iff.mp hc)))
    | cons x xs ih =>
      obtain ⟨_, _, k, h, hx, hc⟩ := Spec.count_succ_iff.mp hc
      cases h
      have hm := ih hc
      rw [Spec.rule_iff, hr]
      exact Spec.orElse_iff.mpr (.inl (Spec.bind_iff.mpr ⟨x, k, hx,
        Spec.bind_iff.mpr ⟨xs, j, hm, Spec.pure_iff.mpr ⟨rfl, rfl, hm.bounds.2⟩⟩⟩))

/-! ## `manyTill` and `many`

`many (not q >>= fun _ => p)`, followed by `q`, runs `q` twice at the end.
The rule name `s` stands for this `many`. These laws are about terms with rule names,
so they are stated for a grammar instead of `≃` and `≃ᵣ`. -/

/-- `p`, unless `q` succeeds here. -/
def Term.unless (q : Term T N B) (p : Term T N A) : Term T N A := .bind (.not q) fun _ => p

/-- `many`, then `q`. Returns the results of `many`. -/
def Term.thenFinish (many : Term T N (List A)) (q : Term T N B) : Term T N (List A) :=
  .bind many fun xs => .bind q fun _ => .pure xs

namespace Laws

variable {s : N (List A)}

/-- What `manyTill` returns, `many` followed by `q` returns too, up to the log. -/
private theorem many_of_manyTill (hs : g _ s = .manyBody (q.unless p) (.rule s)) {i : Nat}
    {log : Log} {o : Outcome (List A)} (h : ManyTill g p q w i log o) :
    ∃ log', Returns g (thenFinish (.rule s) q) w i (log', o) ∧ log.join log' = log := by
  obtain ⟨ρ, hρs, hρ⟩ := Returns.exists_solution g
  have hi i : ρ _ s w i = runWith ρ (.manyBody (q.unless p) (.rule s)) w i := by rw [hρs, hs]
  simp only [← hρ]
  induction h with
  | @stop i _ _ _ hq =>
    rw [← hρ] at hq
    simp [thenFinish, runWith, hi i, manyBody, someOf, Term.unless, Term.not, Term.optional, hq]
  | @stop_committed i _ hq =>
    rw [← hρ] at hq
    simp [thenFinish, runWith, hi i, manyBody, someOf, Term.unless, Term.not, Term.optional, hq]
  | @next i j log₁ log₂ log₃ x o hq hp _ ih =>
    rw [← hρ] at hq hp
    obtain ⟨log', h, hlog⟩ := ih
    refine ⟨log₂.join log', ?_, ?_⟩
    · simp only [thenFinish, runWith] at h ⊢
      have hi := hi i
      rcases hm : ρ _ s w j with _ | ⟨l, ⟨xs, k⟩ | _ | _⟩ <;> simp only [hm] at h
      · simp at h
      · rcases hk : runWith ρ q w k with _ | ⟨l', ⟨b, k'⟩ | _ | _⟩ <;> simp [hk] at h <;>
          (obtain ⟨rfl, rfl⟩ := h
           simp [hi, manyBody, someOf, Term.unless, Term.not, Term.optional, runWith, hq, hp, hm,
             hk, Outcome.cons, Log.join_assoc])
      · exact (many_not_recoverable hs l ((hρ _ (.rule s) ..).mp hm)).elim
      · simp at h
        obtain ⟨rfl, rfl⟩ := h
        simp [hi, manyBody, someOf, Term.unless, Term.not, Term.optional, runWith, hq, hp, hm,
          Outcome.cons]
    · conv => rhs; rw [← hlog]
      simp [Log.join_assoc, Log.join_left_comm]
  | @recoverable i log₁ log₂ hq hp =>
    rw [← hρ] at hq hp
    refine ⟨log₂.join log₁, ?_, by simp [Log.join_comm]⟩
    simp [thenFinish, runWith, hi i, manyBody, someOf, Term.unless, Term.not, Term.optional, hq, hp]
  | @committed i log₁ log₂ hq hp =>
    rw [← hρ] at hq hp
    refine ⟨log₂, ?_, by simp [Log.join_assoc]⟩
    simp [thenFinish, runWith, hi i, manyBody, someOf, Term.unless, Term.not, Term.optional, hq, hp]

/-- If `many` returns, then so does `manyTill`. -/
private theorem manyTill_of_many (hs : g _ s = .manyBody (q.unless p) (.rule s)) {i : Nat}
    {x : Log × Outcome (List A)} (h : Returns g (.rule s) w i x) :
    ∃ log o, ManyTill g p q w i log o := by
  obtain ⟨n, h⟩ := h
  induction n generalizing i x with
  | zero => simp [run, runWith, runRules] at h
  | succ n ih =>
    simp only [run, runWith, runRules, hs, manyBody, someOf, Term.unless, Term.not, Term.optional]
      at h
    rcases hq : runWith (runRules g n) q w i with _ | ⟨log₁, ⟨b, j⟩ | _ | _⟩ <;>
      simp only [hq] at h
    · simp at h
    · exact ⟨_, _, .stop ⟨n, hq⟩⟩
    · rcases hp : runWith (runRules g n) p w i with _ | ⟨log₂, ⟨x, j⟩ | _ | _⟩
      · simp [runWith, hp] at h
      · rcases hm : runRules g n _ s w j with _ | _
        · simp [runWith, hp, hm] at h
        · obtain ⟨_, _, h⟩ := ih hm
          exact ⟨_, _, .next ⟨n, hq⟩ ⟨n, hp⟩ h⟩
      · exact ⟨_, _, .recoverable ⟨n, hq⟩ ⟨n, hp⟩⟩
      · exact ⟨_, _, .committed ⟨n, hq⟩ ⟨n, hp⟩⟩
    · exact ⟨_, _, .stop_committed ⟨n, hq⟩⟩

/-- **`manyTill p q` and `many (not q >>= fun _ => p)` followed by `q` have the same outcomes**,
for all `p` and `q`. In particular, one diverges exactly if the other does. -/
theorem manyTill_eq_many (hr : g _ r = .manyTillBody p q (.rule r))
    (hs : g _ s = .manyBody (q.unless p) (.rule s)) {i : Nat} {o : Outcome (List A)} :
    (∃ log, Returns g (.rule r) w i (log, o)) ↔
      ∃ log, Returns g (thenFinish (.rule s) q) w i (log, o) := by
  simp only [Returns.manyTill_iff hr]
  constructor
  · rintro ⟨log, h⟩
    obtain ⟨log', h, -⟩ := many_of_manyTill hs h
    exact ⟨log', h⟩
  · rintro ⟨log, h⟩
    -- `many` returns, because what follows it does.
    have ⟨x, hx⟩ : ∃ x, Returns g (.rule s) w i x := by
      obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
      simp only [← hρ] at h ⊢
      cases hm : runWith ρ (.rule s) w i with
      | none => simp [thenFinish, runWith] at h hm; simp [hm] at h
      | some x => exact ⟨x, rfl⟩
    obtain ⟨log₁, o₁, h₁⟩ := manyTill_of_many hs hx
    obtain ⟨log₂, h₂, -⟩ := many_of_manyTill hs h₁
    obtain ⟨-, rfl⟩ := Prod.mk.inj (h.unique h₂)
    exact ⟨log₁, h₁⟩

/-- The log of `manyTill` contains the log of `many` followed by `q`: joining them adds nothing.
It may contain more, because `not` hides what `q` expected (`not_manyTill_eq_many_log`). -/
theorem manyTill_log (hr : g _ r = .manyTillBody p q (.rule r))
    (hs : g _ s = .manyBody (q.unless p) (.rule s)) {i : Nat} {log log' : Log}
    {o o' : Outcome (List A)} (h : Returns g (.rule r) w i (log, o))
    (h' : Returns g (thenFinish (.rule s) q) w i (log', o')) : log.join log' = log := by
  obtain ⟨log₂, h₂, hlog⟩ := many_of_manyTill hs ((Returns.manyTill_iff hr).mp h)
  obtain ⟨rfl, -⟩ := Prod.mk.inj (h'.unique h₂)
  exact hlog

end Laws

namespace SpecLaws

variable {s : N (List A)}

/-- `not q` always succeeds as a relation, so it does not restrict what follows. -/
theorem unless_eq (q : Term T N B) (p : Term T N A) : q.unless p ≃ᵣ p := by
  intro σ hσ w i a j
  constructor
  · rintro ⟨_, m, ⟨_, k, ⟨_, _, _, rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩, h⟩, hp⟩
    · exact h.elim
    · obtain ⟨-, rfl, -⟩ := h; exact hp
  · intro h
    have := specWith_bounds hσ h
    have hi : i ≤ w.size := by omega
    exact ⟨(), i, ⟨none, i, .inr ⟨rfl, rfl, hi⟩, rfl, rfl, hi⟩, h⟩

theorem manyTill_eq_many (hr : g _ r = .manyTillBody p q (.rule r))
    (hs : g _ s = .manyBody (q.unless p) (.rule s)) {i j : Nat} {xs : List A} :
    Spec g (.rule r) w i xs j ↔ Spec g (thenFinish (.rule s) q) w i xs j := by
  have hc (m : Nat) := (count_congr xs.length (unless_eq q p)).spec_iff
    (fun _ r => .refl (g _ r)) w i xs m
  simp only [Spec.manyTill_iff hr, thenFinish, Spec.bind_iff, Spec.pure_iff, Spec.many_iff hs]
  constructor
  · rintro ⟨m, b, hxs, hq⟩; exact ⟨xs, m, (hc m).mpr hxs, b, j, hq, rfl, rfl, hq.bounds.2⟩
  · rintro ⟨_, m, hxs, b, _, hq, rfl, rfl, -⟩; exact ⟨m, b, (hc m).mp hxs, hq⟩

/-- For relations, `not q` can be left out. The parser fails this equation:
see `Laws.not_manyTill_eq_many_finish`. -/
theorem manyTill_eq_many_finish (hr : g _ r = .manyTillBody p q (.rule r))
    (hs : g _ s = .manyBody p (.rule s)) {i j : Nat} {xs : List A} :
    Spec g (.rule r) w i xs j ↔ Spec g (thenFinish (.rule s) q) w i xs j := by
  simp only [Spec.manyTill_iff hr, thenFinish, Spec.bind_iff, Spec.pure_iff, Spec.many_iff hs]
  constructor
  · rintro ⟨m, b, hxs, hq⟩; exact ⟨xs, m, hxs, b, j, hq, rfl, rfl, hq.bounds.2⟩
  · rintro ⟨_, m, hxs, b, _, hq, rfl, rfl, -⟩; exact ⟨m, b, hxs, hq⟩

end SpecLaws

/-! ## Completeness -/

/-- **Completeness of `manyTill`.** Let `D` be the positions where the text after `manyTill p q`
may start. The following is enough at every position `k` from `i` on:

- `q` loses no result that stops in `D`.
- If `q` does not fail recoverably, reading a `p` instead does not lead to `D`.
- If `q` fails recoverably, `p` loses nothing that `manyTill p q` can continue to `D`,
  and it consumes input whenever it succeeds.

It is not necessary, because it also restricts positions that are never reached. -/
theorem Lossless.manyTill (hr : g _ r = .manyTillBody p q (.rule r)) {D : Nat → Prop} {i : Nat}
    (hi : i ≤ w.size) (hq : ∀ k, i ≤ k → k ≤ w.size → Lossless g w q k fun _ j => D j)
    (stop : ∀ k, i ≤ k → k ≤ w.size → (∀ log, ¬ Returns g q w k (log, .recoverable)) →
      ∀ a m xs j, Spec g p w k a m → Spec g (.rule r) w m xs j → ¬ D j)
    (hp : ∀ k, i ≤ k → k ≤ w.size → ∀ log, Returns g q w k (log, .recoverable) →
      Lossless g w p k fun _ m => ∃ xs j, Spec g (.rule r) w m xs j ∧ D j)
    (consumes : ∀ k, i ≤ k → k ≤ w.size → ∀ log, Returns g q w k (log, .recoverable) →
      ∀ log' a, ¬ Returns g p w k (log', .success a k)) :
    Lossless g w (.rule r) i fun _ j => D j := by
  -- Every iteration leaves less input.
  induction hd : w.size - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    subst hd
    have hi' := Nat.le_refl i
    have not_rec {log o} (h : Returns g (.bind q fun _ => .pure ([] : List A)) w i (log, o))
        (ho : o ≠ .recoverable) (log') : ¬ Returns g q w i (log', .recoverable) := fun h' =>
      ho (Prod.mk.inj (h.unique (h'.bind_recoverable _))).2
    have no_more {xs j} (h : Spec g (someOf p (.rule r)) w i xs j)
        (hn : ∀ log, ¬ Returns g q w i (log, .recoverable)) : ¬ D j := by
      obtain ⟨a, m, ha, h⟩ := Spec.bind_iff.mp h
      obtain ⟨ys, _, hys, h⟩ := Spec.bind_iff.mp h
      obtain ⟨-, rfl, -⟩ := Spec.pure_iff.mp h
      exact stop i hi' hi hn a m ys _ ha hys
    refine .rule (hr ▸ .orElse (.bind ?_ fun _ _ _ _ => .pure ..)
      (fun _ _ _ h _ _ hs hD => (no_more hs (not_rec h (by simp)) hD).elim)
      (fun log h => ?_) fun _ h _ _ hs => no_more hs (not_rec h (by simp)))
    · refine (hq i hi' hi).anti fun b m ⟨_, j, h, hD⟩ => ?_
      obtain ⟨-, rfl, -⟩ := Spec.pure_iff.mp h
      exact hD
    · -- The left side fails recoverably only if `q` does.
      have hrec : ∃ log, Returns g q w i (log, .recoverable) := by
        obtain ⟨log', o, h', -⟩ := (hq i hi' hi).decides
        cases o with
        | success => simpa using h.unique (h'.bind_success ⟨0, rfl⟩)
        | recoverable => exact ⟨_, h'⟩
        | committed => simpa using h.unique (h'.bind_committed _)
      obtain ⟨_, hrec⟩ := hrec
      refine .bind ((hp i hi' hi _ hrec).anti fun a m ⟨ys, j, hs, hD⟩ => ?_) fun _ a m ha => ?_
      · obtain ⟨xs, _, hs, h⟩ := Spec.bind_iff.mp hs
        obtain ⟨-, rfl, -⟩ := Spec.pure_iff.mp h
        exact ⟨xs, _, hs, hD⟩
      · obtain ⟨him, hm⟩ := ha.bounds hi
        have : i ≠ m := fun e => by subst e; exact consumes i hi' hi _ hrec _ a ha
        have ih := ih (w.size - m) (by omega) hm (fun k hk => hq k (by omega))
          (fun k hk => stop k (by omega)) (fun k hk => hp k (by omega))
          (fun k hk => consumes k (by omega)) rfl
        refine .bind (ih.anti fun xs j ⟨_, _, h, hD⟩ => ?_) fun _ _ _ _ => .pure ..
        obtain ⟨-, rfl, -⟩ := Spec.pure_iff.mp h
        exact hD

/-! ## Examples -/

section Examples

private inductive Rule (A : Type) : Type → Type
  | till : Rule A (List A)
  | many : Rule A (List A)

/-- `till` is `manyTill p q`, and `many` is `many m`. -/
private def grammar (p : Term T (Rule A) A) (q : Term T (Rule A) B) (m : Term T (Rule A) A) :
    Grammar T (Rule A)
  | _, .till => .manyTillBody p q (.rule .till)
  | _, .many => .manyBody m (.rule .many)

private def char (c : Char) : Term Char N Char := .satisfy c.toString (· == c)

/-- The outcome and the labels of the log. -/
private def view {A : Type} :
    Option (Log × Outcome A) → Option (Nat × List Label) × Option (A × Nat)
  | some (log, .success a j) => (log.map fun (k, x) => (k, x.toList), some (a, j))
  | some (log, _) => (log.map fun (k, x) => (k, x.toList), none)
  | none => (none, none)

/-! ### The equations that fail -/

/-- The logs may differ. Here `q` reads a token before it fails. `not` hides that,
while `manyTill` reports what `q` expected after the token. -/
theorem Laws.not_manyTill_eq_many_log :
    ¬ ∀ (p q : Term Char (Rule Char) Char) (w : Array Char) x,
      Returns (grammar p q (q.unless p)) (.rule .till) w 0 x ↔
        Returns (grammar p q (q.unless p)) (thenFinish (.rule .many) q) w 0 x := fun h => by
  let q : Term Char (Rule Char) Char := .bind .item fun _ => .expected "b"
  have h₁ : Returns (grammar .item q (q.unless .item)) (.rule .till) #['a'] 0
      (some (1, {"b"}), .recoverable) :=
    ⟨2, by simp [run, runWith, runRules, grammar, manyTillBody, someOf, q]⟩
  have h₂ : Returns (grammar .item q (q.unless .item)) (thenFinish (.rule .many) q) #['a'] 0
      (none, .recoverable) :=
    ⟨2, by simp [run, runWith, runRules, grammar, manyBody, someOf, q, thenFinish, Term.unless,
      Term.not, Term.optional]⟩
  simpa using ((h _ _ _ _).mp h₁).unique h₂

-- The difference shows in error messages. `q` is "a" and then "b", and the input is "a".
private def ab : Term Char (Rule Char) Char := .bind (char 'a') fun _ => char 'b'
private def abGrammar := grammar (char 'a') ab (ab.unless (char 'a'))
#guard view (run abGrammar 9 (.rule .till) #['a'] 0) == (some (1, ["a", "b"]), none)
#guard view (run abGrammar 9 (thenFinish (.rule .many) ab) #['a'] 0) == (some (1, ["a"]), none)

/-- Without `not q`, `many p` may read the terminator, and then `q` fails. -/
theorem Laws.not_manyTill_eq_many_finish :
    ¬ ∀ (p q : Term Char (Rule Char) Char) (w : Array Char) o,
      (∃ log, Returns (grammar p q p) (.rule .till) w 0 (log, o)) ↔
        ∃ log, Returns (grammar p q p) (thenFinish (.rule .many) q) w 0 (log, o) := fun h => by
  obtain ⟨_, h⟩ := (h .item .item #['a'] (.success [] 1)).mp
    ⟨none, 1, by simp [run, runWith, runRules, grammar, manyTillBody]⟩
  have h' : Returns (grammar .item .item .item) (thenFinish (.rule .many) .item) #['a'] 0
      (none, .recoverable) :=
    ⟨2, by simp [run, runWith, runRules, grammar, manyBody, someOf, thenFinish]⟩
  simpa using h.unique h'

/-! ### Termination -/

/-- The condition of `manyTill_terminates` is not necessary. On "a", `item` succeeds at once.
At the end of the input the repetition would diverge, but it never gets there. -/
example : let g := grammar (T := Char) (.pure ()) .item (.pure ())
    (∃ x, Returns g (.rule .till) #['a'] 0 x) ∧
      ¬ ManyTill.Progress g (.pure ()) .item #['a'] 1 :=
  ⟨⟨(none, .success [] 1), 1, by simp [run, runWith, runRules, grammar, manyTillBody]⟩,
    fun h => h.consumes none ⟨0, by simp [run, runWith]⟩ none () ⟨0, rfl⟩⟩

/-! ### Completeness -/

private def semicolon : Term Char (Rule Char) Char := char ';'
private def other : Term Char (Rule Char) Char := .satisfy "other" (· != ';')
private def untilSemicolon := grammar other semicolon other

/-- If `p` cannot read what `q` starts with, the condition holds for every input. -/
private theorem untilSemicolon_lossless (w : Array Char) :
    Lossless untilSemicolon w (.rule .till) 0 (.all w) := by
  refine .manyTill (D := (· = w.size)) rfl (Nat.zero_le _) (fun _ _ _ => .satisfy ..)
    (fun k _ _ hq a m _ _ ha _ _ => ?_) (fun _ _ _ _ _ => .satisfy ..)
    fun k _ hk _ _ _ a ha => ?_
  · obtain ⟨hw, ha, -⟩ := Spec.satisfy_iff.mp ha
    obtain ⟨log, h⟩ := Returns.satisfy_recoverable (g := untilSemicolon) (l := ';'.toString)
      (f := (· == ';')) fun t ht => by
        obtain rfl := Option.some.inj (hw.symm.trans ht)
        simpa using ha
    exact hq log h
  · obtain ⟨-, -, h⟩ := Spec.satisfy_iff.mp (soundness hk ha)
    omega

/-- On every input, the parser finds every way to read the whole input. -/
theorem untilSemicolon_complete (w : Array Char) (a : List Char) :
    (∃ log j, Returns untilSemicolon (.complete (.rule .till)) w 0 (log, .success a j)) ↔
      Spec untilSemicolon (.rule .till) w 0 a w.size :=
  (untilSemicolon_lossless w).complete_iff (Nat.zero_le _) a

/-- If `p` can read the terminator, completeness may fail. On ";;", the relation allows
the first `;` as a `p`, but the parser stops there, and then `eof` fails. -/
theorem manyTill_not_complete : let g := grammar .item semicolon .item
    Spec g (.rule .till) #[';', ';'] 0 [';'] 2 ∧
      ∀ log a j, ¬ Returns g (.complete (.rule .till)) #[';', ';'] 0 (log, .success a j) := by
  refine ⟨(Spec.manyTill_iff rfl).mpr ⟨1, ';', ?_, Spec.satisfy_iff.mpr ⟨rfl, rfl, rfl⟩⟩,
    fun log a j h => ?_⟩
  · exact Spec.count_succ_iff.mpr ⟨';', [], 1, rfl, Spec.item_iff.mpr ⟨rfl, rfl⟩,
      Spec.count_zero_iff.mpr ⟨rfl, rfl, by simp⟩⟩
  · have h' : Returns (grammar .item semicolon .item) (.complete (.rule .till)) #[';', ';'] 0
        (some (1, {"end of input"}), .recoverable) :=
      ⟨1, by simp [run, runWith, runRules, grammar, manyTillBody, semicolon, char, Term.complete,
        Term.satisfy, Term.eof, Term.not, Term.optional]⟩
    simpa using h.unique h'

/-- The condition of `Lossless.manyTill` is not necessary: it asks that `p` consumes input
at every position where `q` fails. Here `p` does not at 1, which is never reached. -/
example : let p : Term Char (Rule Unit) Unit :=
      .bind .position fun k => if k = 1 then .pure () else .empty
    let g := grammar p .item p
    Lossless g #['a'] (.rule .till) 0 (.all #['a']) ∧
      Returns g .item #['a'] 1 (none, .recoverable) ∧
      Returns g p #['a'] 1 (none, .success () 1) := by
  refine ⟨?_, ⟨0, by simp [run, runWith]⟩, 0, by simp [run, runWith]⟩
  refine .rule (.orElse_of_disjoint (.bind (.item ..) fun _ _ _ _ => .pure ..)
    (.bind (.bind (.position ..) fun _ k _ hk => ?_) fun _ _ _ h => ?_) (.inl fun _ _ h _ => ?_))
  · split
    · exact .pure ..
    · exact .empty ..
  · obtain ⟨n, h⟩ := h
    simp [run, runWith] at h
  · obtain ⟨_, _, h, -⟩ := Spec.bind_iff.mp h
    obtain ⟨_, _, hk, h⟩ := Spec.bind_iff.mp h
    obtain ⟨rfl, rfl, -⟩ := Spec.position_iff.mp hk
    exact Spec.not_empty h

end Examples

end Sectio
