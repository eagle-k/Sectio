import Sectio.Soundness

/-!
# Completeness

The converse of soundness fails in general (`not_complete`), because `p ⊕ q` never returns to `q`
once `p` has succeeded or committed. This file gives a condition under which it holds.

The condition `Lossless g w t i C` looks at one run of `t`. It asks that the run returns, and that
no choice that it reaches discards a result that is still needed. Which results are needed depends
on what follows. For example, `many digit` may stop after any number of digits according to `Spec`,
but if the whole input must be read, only one of these results is of use. The set `C` contains the
needed results.

The condition is sufficient, but not necessary (`lossless_not_necessary`).
-/

namespace Sectio

variable {T : Type} {N : Type → Type} {A B : Type}

/-! ## The parser, form by form -/

section Returns

variable {g : Grammar T N} {w : Array T} {i j : Nat} {log log' : Log}

theorem Returns.bind_success {p : Term T N A} {k : A → Term T N B} {a : A} {o : Outcome B}
    (hp : Returns g p w i (log, .success a j)) (hk : Returns g (k a) w j (log', o)) :
    Returns g (.bind p k) w i (log.join log', o) := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  rw [← hρ] at *
  simp [runWith, hp, hk]

theorem Returns.bind_recoverable {p : Term T N A} (k : A → Term T N B)
    (hp : Returns g p w i (log, .recoverable)) :
    Returns g (.bind p k) w i (log, .recoverable) := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  rw [← hρ] at *
  simp [runWith, hp]

theorem Returns.bind_committed {p : Term T N A} (k : A → Term T N B)
    (hp : Returns g p w i (log, .committed)) :
    Returns g (.bind p k) w i (log, .committed) := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  rw [← hρ] at *
  simp [runWith, hp]

theorem Returns.orElse_success {p : Term T N A} (q : Term T N A) {a : A}
    (hp : Returns g p w i (log, .success a j)) :
    Returns g (.orElse p q) w i (log, .success a j) := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  rw [← hρ] at *
  simp [runWith, hp]

theorem Returns.orElse_recoverable {p q : Term T N A} {o : Outcome A}
    (hp : Returns g p w i (log, .recoverable)) (hq : Returns g q w i (log', o)) :
    Returns g (.orElse p q) w i (log.join log', o) := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  rw [← hρ] at *
  simp [runWith, hp, hq]

theorem Returns.orElse_committed {p : Term T N A} (q : Term T N A)
    (hp : Returns g p w i (log, .committed)) :
    Returns g (.orElse p q) w i (log, .committed) := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  rw [← hρ] at *
  simp [runWith, hp]

theorem Returns.quiet {p : Term T N A} {o : Outcome A} (hp : Returns g p w i (log, o)) :
    Returns g (.quiet p) w i (none, o) := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  rw [← hρ] at *
  simp [runWith, hp]

theorem Returns.label (l : Label) {p : Term T N A} {o : Outcome A}
    (hp : Returns g p w i (log, o)) : ∃ log', Returns g (.label l p) w i (log', o) := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  simp only [← hρ] at *
  cases log <;> simp [runWith, hp]

end Returns

/-! ## The relation, form by form -/

section Spec

variable {g : Grammar T N} {w : Array T} {i j : Nat}

theorem Spec.pure_iff {a b : A} :
    Spec g (.pure b) w i a j ↔ a = b ∧ j = i ∧ i ≤ w.size := by
  rw [Spec.eq_specWith]; exact .rfl

theorem Spec.item_iff {t : T} : Spec g .item w i t j ↔ w[i]? = some t ∧ j = i + 1 := by
  rw [Spec.eq_specWith]; exact .rfl

theorem Spec.position_iff {n : Nat} :
    Spec g .position w i n j ↔ n = i ∧ j = i ∧ i ≤ w.size := by
  rw [Spec.eq_specWith]; exact .rfl

theorem Spec.not_empty {a : A} : ¬ Spec g .empty w i a j := fun ⟨_, h⟩ => h

theorem Spec.not_abort {a : A} : ¬ Spec g .abort w i a j := fun ⟨_, h⟩ => h

theorem Spec.not_expected {l : Label} {a : A} : ¬ Spec g (.expected l) w i a j := fun ⟨_, h⟩ => h

theorem Spec.bind_iff {p : Term T N A} {k : A → Term T N B} {b : B} :
    Spec g (.bind p k) w i b j ↔ ∃ a m, Spec g p w i a m ∧ Spec g (k a) w m b j := by
  rw [Spec.eq_specWith]; simp only [specWith, ← Spec.eq_specWith]

theorem Spec.orElse_iff {p q : Term T N A} {a : A} :
    Spec g (.orElse p q) w i a j ↔ Spec g p w i a j ∨ Spec g q w i a j := by
  rw [Spec.eq_specWith]; simp only [specWith, ← Spec.eq_specWith]

theorem Spec.quiet_iff {p : Term T N A} {a : A} :
    Spec g (.quiet p) w i a j ↔ Spec g p w i a j := .rfl

theorem Spec.label_iff {l : Label} {p : Term T N A} {a : A} :
    Spec g (.label l p) w i a j ↔ Spec g p w i a j := .rfl

end Spec

/-! ## The condition -/

/-- A set of results: `C a j` says that the result `a`, stopping at `j`, is still needed. -/
abbrev Needed (A : Type) := A → Nat → Prop

/-- What `p` has to provide in `p >>= k`: the results from which `k` can reach a needed one. -/
def Needed.before (g : Grammar T N) (w : Array T) (k : A → Term T N B) (C : Needed B) : Needed A :=
  fun a m => ∃ b j, Spec g (k a) w m b j ∧ C b j

/-- `Lossless g w t i C`: the parser of `t` returns at `i`, and no choice that it reaches discards
a result in `C`. For a choice `p ⊕ q`, this depends on the outcome of `p`:

- success: every needed result of `q` is also a result of `p`.
- recoverable: nothing is discarded, because `q` runs.
- committed: `q` has no needed result. -/
inductive Lossless (g : Grammar T N) (w : Array T) :
    {A : Type} → Term T N A → Nat → Needed A → Prop where
  | pure {A : Type} (a : A) (i : Nat) (C : Needed A) : Lossless g w (.pure a) i C
  | empty {A : Type} (i : Nat) (C : Needed A) : Lossless g w .empty i C
  | abort {A : Type} (i : Nat) (C : Needed A) : Lossless g w .abort i C
  | expected {A : Type} (l : Label) (i : Nat) (C : Needed A) : Lossless g w (.expected l) i C
  | item (i : Nat) (C : Needed T) : Lossless g w .item i C
  | position (i : Nat) (C : Needed Nat) : Lossless g w .position i C
  | bind {A B : Type} {p : Term T N A} {k : A → Term T N B} {i : Nat} {C : Needed B}
      (hp : Lossless g w p i (.before g w k C))
      (hk : ∀ log a m, Returns g p w i (log, .success a m) → Lossless g w (k a) m C) :
      Lossless g w (.bind p k) i C
  | orElse {A : Type} {p q : Term T N A} {i : Nat} {C : Needed A}
      (hp : Lossless g w p i C)
      (success : ∀ log a j, Returns g p w i (log, .success a j) →
        ∀ b k, Spec g q w i b k → C b k → Spec g p w i b k)
      (recoverable : ∀ log, Returns g p w i (log, .recoverable) → Lossless g w q i C)
      (committed : ∀ log, Returns g p w i (log, .committed) →
        ∀ b k, Spec g q w i b k → ¬ C b k) :
      Lossless g w (.orElse p q) i C
  | quiet {A : Type} {p : Term T N A} {i : Nat} {C : Needed A}
      (hp : Lossless g w p i C) : Lossless g w (.quiet p) i C
  | label {A : Type} {l : Label} {p : Term T N A} {i : Nat} {C : Needed A}
      (hp : Lossless g w p i C) : Lossless g w (.label l p) i C
  | rule {A : Type} {r : N A} {i : Nat} {C : Needed A}
      (hr : Lossless g w (g A r) i C) : Lossless g w (.rule r) i C

variable {g : Grammar T N} {w : Array T}

/-- **Completeness.** Under the condition `Lossless`, the parser returns, and every needed result
that `Spec` allows is the one that the parser returns. In particular, after a failure there is none.

That the parser returns does not follow from what is asked of the choices. It is part of `Lossless`,
because the definition is inductive: a derivation is finite, and it follows every rule that the run
unfolds. The rule `r = r` diverges without reaching a choice, and has no derivation. -/
theorem Lossless.decides {t : Term T N A} {i : Nat} {C : Needed A} (h : Lossless g w t i C) :
    ∃ log o, Returns g t w i (log, o) ∧ ∀ b k, Spec g t w i b k → C b k → o = .success b k := by
  induction h with
  | pure a i C =>
    refine ⟨none, .success a i, ⟨0, rfl⟩, fun b k h _ => ?_⟩
    obtain ⟨rfl, rfl, -⟩ := Spec.pure_iff.mp h
    rfl
  | empty i C => exact ⟨_, _, ⟨0, rfl⟩, fun _ _ h => (Spec.not_empty h).elim⟩
  | abort i C => exact ⟨_, _, ⟨0, rfl⟩, fun _ _ h => (Spec.not_abort h).elim⟩
  | expected l i C => exact ⟨_, _, ⟨0, rfl⟩, fun _ _ h => (Spec.not_expected h).elim⟩
  | item i C =>
    cases hw : w[i]? with
    | some t =>
      refine ⟨none, .success t (i + 1), ⟨0, by simp [run, runWith, hw]⟩, fun b k h _ => ?_⟩
      obtain ⟨hb, rfl⟩ := Spec.item_iff.mp h
      rw [Option.some.inj (hw.symm.trans hb)]
    | none =>
      refine ⟨none, .recoverable, ⟨0, by simp [run, runWith, hw]⟩, fun b k h => ?_⟩
      simp [Spec.item_iff, hw] at h
  | position i C =>
    refine ⟨none, .success i i, ⟨0, rfl⟩, fun b k h _ => ?_⟩
    obtain ⟨rfl, rfl, -⟩ := Spec.position_iff.mp h
    rfl
  | bind _ _ ihp ihk =>
    obtain ⟨log, o, hp, dp⟩ := ihp
    cases o with
    | success a m =>
      obtain ⟨log', o, hk, dk⟩ := ihk _ _ _ hp
      refine ⟨_, o, hp.bind_success hk, fun b j h hC => ?_⟩
      -- `p` has only one result from which a needed one can be reached.
      obtain ⟨a', m', hp', hk'⟩ := Spec.bind_iff.mp h
      cases dp _ _ hp' ⟨b, j, hk', hC⟩
      exact dk b j hk' hC
    | recoverable =>
      refine ⟨_, _, hp.bind_recoverable _, fun b j h hC => ?_⟩
      obtain ⟨a, m, hp', hk'⟩ := Spec.bind_iff.mp h
      cases dp _ _ hp' ⟨b, j, hk', hC⟩
    | committed =>
      refine ⟨_, _, hp.bind_committed _, fun b j h hC => ?_⟩
      obtain ⟨a, m, hp', hk'⟩ := Spec.bind_iff.mp h
      cases dp _ _ hp' ⟨b, j, hk', hC⟩
  | orElse _ success _ committed ihp ihq =>
    obtain ⟨log, o, hp, dp⟩ := ihp
    cases o with
    | success a j =>
      exact ⟨_, _, hp.orElse_success _, fun b k h hC =>
        (Spec.orElse_iff.mp h).elim (dp b k · hC)
          fun h => dp b k (success _ _ _ hp b k h hC) hC⟩
    | recoverable =>
      obtain ⟨log', o, hq, dq⟩ := ihq _ hp
      exact ⟨_, o, hp.orElse_recoverable hq, fun b k h hC =>
        (Spec.orElse_iff.mp h).elim (fun h => nomatch dp b k h hC) (dq b k · hC)⟩
    | committed =>
      exact ⟨_, _, hp.orElse_committed _, fun b k h hC =>
        (Spec.orElse_iff.mp h).elim (dp b k · hC) fun h => (committed _ hp b k h hC).elim⟩
  | quiet _ ih =>
    obtain ⟨log, o, hp, dp⟩ := ih
    exact ⟨_, o, hp.quiet, dp⟩
  | label _ ih =>
    obtain ⟨log, o, hp, dp⟩ := ih
    obtain ⟨log', hp⟩ := hp.label _
    exact ⟨log', o, hp, dp⟩
  | rule _ ih =>
    obtain ⟨log, o, hp, dp⟩ := ih
    exact ⟨log, o, (Returns.rule_iff ..).mpr hp, fun b k h => dp b k ((Spec.rule_iff ..).mp h)⟩

/-- On the needed results, the parser and the relation are the same. -/
theorem Lossless.returns_iff {t : Term T N A} {i j : Nat} {a : A} {C : Needed A}
    (h : Lossless g w t i C) (hi : i ≤ w.size) (hC : C a j) :
    (∃ log, Returns g t w i (log, .success a j)) ↔ Spec g t w i a j := by
  refine ⟨fun ⟨_, h⟩ => soundness hi h, fun hs => ?_⟩
  obtain ⟨log, o, ht, d⟩ := h.decides
  exact ⟨log, d _ _ hs hC ▸ ht⟩

/-- **Uniqueness of the needed result.** `Spec` allows at most one result in `C`: one value and one
stop position. There may be more results outside `C`. This is not unambiguity of the grammar, which
is about derivations: the same result may be derived in several ways. -/
theorem Lossless.unique {t : Term T N A} {i j k : Nat} {a b : A} {C : Needed A}
    (h : Lossless g w t i C) (ha : Spec g t w i a j) (hCa : C a j)
    (hb : Spec g t w i b k) (hCb : C b k) : a = b ∧ j = k := by
  obtain ⟨_, o, -, d⟩ := h.decides
  simpa using (d _ _ ha hCa).symm.trans (d _ _ hb hCb)

/-- `pure a ⊕ pure a` derives its result in two ways, and still satisfies the condition. -/
example (a : A) (i : Nat) (C : Needed A) : Lossless g w (.orElse (.pure a) (.pure a)) i C :=
  .orElse (.pure ..) (fun _ _ _ _ _ _ h _ => h) (fun _ _ => .pure ..)
    fun _ ⟨_, h⟩ => by simp [run, runWith] at h

/-- The fewer results are needed, the weaker the condition. -/
theorem Lossless.anti {t : Term T N A} {i : Nat} {C D : Needed A}
    (h : Lossless g w t i C) (hDC : ∀ a j, D a j → C a j) : Lossless g w t i D := by
  induction h with
  | pure => exact .pure ..
  | empty => exact .empty ..
  | abort => exact .abort ..
  | expected => exact .expected ..
  | item => exact .item ..
  | position => exact .position ..
  | bind _ _ ihp ihk =>
    exact .bind (ihp fun _ _ ⟨b, j, hs, hD⟩ => ⟨b, j, hs, hDC _ _ hD⟩)
      fun _ _ _ hp => ihk _ _ _ hp hDC
  | orElse _ hs _ hc ihp ihq =>
    exact .orElse (ihp hDC) (fun _ _ _ hp b k hq hD => hs _ _ _ hp b k hq (hDC _ _ hD))
      (fun _ hp => ihq _ hp hDC) fun _ hp b k hq hD => hc _ hp b k hq (hDC _ _ hD)
  | quiet _ ih => exact .quiet (ih hDC)
  | label _ ih => exact .label (ih hDC)
  | rule _ ih => exact .rule (ih hDC)

/-! ## Reading the whole input

The needed results are those that stop at the end of the input. The term `eof` cannot express this,
because `Spec` lets `not` succeed whatever follows (`Spec.eof`). -/

/-- The results that have read the whole input. -/
def Needed.all (w : Array T) : Needed A := fun _ j => j = w.size

/-- `p`, followed by `eof`. This is how `Parser.runAll` runs `p`. -/
def Term.complete (p : Term T N A) : Term T N A := .bind p fun a => .bind .eof fun _ => .pure a

/-- According to `Spec`, `eof` succeeds everywhere. -/
theorem Spec.eof {i : Nat} (hi : i ≤ w.size) : Spec g .eof w i () i := by
  simp only [Term.eof, Term.not, Term.optional, Spec.orElse_iff, Spec.quiet_iff, Spec.bind_iff]
  exact .inl ⟨none, i, .inr (Spec.pure_iff.mpr ⟨rfl, rfl, hi⟩), Spec.pure_iff.mpr ⟨rfl, rfl, hi⟩⟩

theorem Returns.eof : Returns g .eof w w.size (none, .success () w.size) :=
  ⟨0, by simp [run, runWith, Term.eof, Term.not, Term.optional]⟩

/-- `eof` succeeds only at the end. -/
theorem Returns.eof_end {i j : Nat} {log : Log} (hi : i ≤ w.size)
    (h : Returns g .eof w i (log, .success () j)) : i = w.size ∧ j = w.size := by
  obtain ⟨n, h⟩ := h
  by_cases hlt : i < w.size
  · simp [run, runWith, Term.eof, Term.not, Term.optional, hlt] at h
  · obtain rfl : i = w.size := by omega
    simp [run, runWith, Term.eof, Term.not, Term.optional] at h
    exact ⟨rfl, h.2.symm⟩

/-- **Completeness for the whole input.** If `p` returns, and no choice discards a result that
reads the whole input, then running `p` with `eof` finds exactly the results of `p` that do. -/
theorem Lossless.complete_iff {p : Term T N A} {i : Nat} (h : Lossless g w p i (.all w))
    (hi : i ≤ w.size) (a : A) :
    (∃ log j, Returns g p.complete w i (log, .success a j)) ↔ Spec g p w i a w.size := by
  constructor
  · rintro ⟨log, j, hr⟩
    obtain ⟨log', o, hp, d⟩ := h.decides
    cases o with
    | success b m =>
      have hm := (hp.bounds hi).2
      obtain ⟨le, oe, he⟩ : ∃ le oe, Returns g .eof w m (le, oe) := by
        by_cases hlt : m < w.size
        · exact ⟨some (m, {"end of input"}), .recoverable, 0, by
            simp [run, runWith, Term.eof, Term.not, Term.optional, hlt, Log.join]⟩
        · obtain rfl : m = w.size := by omega
          exact ⟨_, _, Returns.eof⟩
      cases oe with
      | success u n =>
        obtain ⟨rfl, rfl⟩ := he.eof_end hm
        have := hr.unique (hp.bind_success (he.bind_success ⟨0, rfl⟩))
        simp only [Prod.mk.injEq, Outcome.success.injEq] at this
        exact this.2.1 ▸ soundness hi hp
      | recoverable => simpa using hr.unique (hp.bind_success (he.bind_recoverable _))
      | committed => simpa using hr.unique (hp.bind_success (he.bind_committed _))
    | recoverable => simpa using hr.unique (hp.bind_recoverable _)
    | committed => simpa using hr.unique (hp.bind_committed _)
  · intro hs
    obtain ⟨log, hp⟩ := (h.returns_iff hi rfl).mpr hs
    exact ⟨_, _, hp.bind_success (Returns.eof.bind_success ⟨0, rfl⟩)⟩

/-! ## The condition without `C`

The simplest version of the condition does not look at what follows a choice. It is a special case
of `Lossless`, but `many` rarely satisfies it (`many_not_included`). -/

/-- Every choice `p ⊕ q` that the parser of `t` reaches at `i` satisfies the following:
if `p` succeeds, every result of `q` is one of `p`, and if `p` commits, `q` has no results. -/
inductive Included (g : Grammar T N) (w : Array T) : {A : Type} → Term T N A → Nat → Prop where
  | pure {A : Type} (a : A) (i : Nat) : Included g w (.pure a) i
  | empty {A : Type} (i : Nat) : Included g w (.empty (A := A)) i
  | abort {A : Type} (i : Nat) : Included g w (.abort (A := A)) i
  | expected {A : Type} (l : Label) (i : Nat) : Included g w (.expected (A := A) l) i
  | item (i : Nat) : Included g w .item i
  | position (i : Nat) : Included g w .position i
  | bind {A B : Type} {p : Term T N A} {k : A → Term T N B} {i : Nat} (hp : Included g w p i)
      (hk : ∀ log a m, Returns g p w i (log, .success a m) → Included g w (k a) m) :
      Included g w (.bind p k) i
  | orElse {A : Type} {p q : Term T N A} {i : Nat} (hp : Included g w p i)
      (success : ∀ log a j, Returns g p w i (log, .success a j) →
        ∀ b k, Spec g q w i b k → Spec g p w i b k)
      (recoverable : ∀ log, Returns g p w i (log, .recoverable) → Included g w q i)
      (committed : ∀ log, Returns g p w i (log, .committed) → ∀ b k, ¬ Spec g q w i b k) :
      Included g w (.orElse p q) i
  | quiet {A : Type} {p : Term T N A} {i : Nat} (hp : Included g w p i) :
      Included g w (.quiet p) i
  | label {A : Type} {l : Label} {p : Term T N A} {i : Nat} (hp : Included g w p i) :
      Included g w (.label l p) i
  | rule {A : Type} {r : N A} {i : Nat} (hr : Included g w (g A r) i) : Included g w (.rule r) i

theorem Included.lossless {t : Term T N A} {i : Nat} (h : Included g w t i) (C : Needed A) :
    Lossless g w t i C := by
  induction h with
  | pure => exact .pure ..
  | empty => exact .empty ..
  | abort => exact .abort ..
  | expected => exact .expected ..
  | item => exact .item ..
  | position => exact .position ..
  | bind _ _ ihp ihk => exact .bind (ihp _) fun _ _ _ hp => ihk _ _ _ hp C
  | orElse _ hs _ hc ihp ihq =>
    exact .orElse (ihp C) (fun _ _ _ hp b k hq _ => hs _ _ _ hp b k hq) (fun _ hp => ihq _ hp C)
      fun _ hp b k hq _ => hc _ hp b k hq
  | quiet _ ih => exact .quiet (ih C)
  | label _ ih => exact .label (ih C)
  | rule _ ih => exact .rule (ih C)

/-- Under the simplest condition, the parser and the relation are the same everywhere. -/
theorem Included.returns_iff {t : Term T N A} {i j : Nat} {a : A}
    (h : Included g w t i) (hi : i ≤ w.size) :
    (∃ log, Returns g t w i (log, .success a j)) ↔ Spec g t w i a j :=
  (h.lossless fun _ _ => True).returns_iff hi trivial

/-- If `p` succeeds at `i`, `many p` does not satisfy the simplest condition there,
because `Spec` also allows it to stop at once. -/
theorem many_not_included {p : Term T N A} {r : N (List A)} (hr : g _ r = .manyBody p (.rule r))
    {i j : Nat} (hi : i ≤ w.size) {log : Log} {a : A}
    (hp : Returns g p w i (log, .success a j)) : ¬ Included g w (.rule r) i := by
  intro h
  have hnil : Spec g (.rule r) w i [] i := by
    rw [Spec.rule_iff, hr]
    exact Spec.orElse_iff.mpr (.inr (Spec.pure_iff.mpr ⟨rfl, rfl, hi⟩))
  obtain ⟨_, hnil⟩ := (h.returns_iff hi).mpr hnil
  rw [Returns.rule_iff, hr] at hnil
  -- The parser cannot return `[]`, because `p` succeeds.
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  rw [← hρ] at hp hnil
  simp only [Term.manyBody, Term.someOf, runWith, hp] at hnil
  cases hm : ρ _ r w j with
  | none => simp [hm] at hnil
  | some x =>
    obtain ⟨log, _ | _ | _⟩ := x
    · simp [hm] at hnil
    · exact many_not_recoverable hr log ((hρ ..).mp hm)
    · simp [hm] at hnil

/-! ## Predictive choices -/

/-- A choice loses nothing if one of its two sides is ruled out: `q` has no needed result,
or `p` fails recoverably. Grammars that are LL(1) decide this by the next token. -/
theorem Lossless.orElse_of_disjoint {p q : Term T N A} {i : Nat} {C : Needed A}
    (hp : Lossless g w p i C) (hq : Lossless g w q i C)
    (h : (∀ b k, Spec g q w i b k → ¬ C b k) ∨ ∃ log, Returns g p w i (log, .recoverable)) :
    Lossless g w (.orElse p q) i C := by
  refine .orElse hp (fun _ _ _ hs b k hb hC => ?_) (fun _ _ => hq) fun _ hc b k hb hC => ?_
  · rcases h with h | ⟨_, h⟩
    · exact (h b k hb hC).elim
    · simpa using hs.unique h
  · rcases h with h | ⟨_, h⟩
    · exact h b k hb hC
    · simpa using hc.unique h

/-- A single token never loses anything, whatever is needed. -/
theorem Lossless.satisfy (l : Label) (f : T → Bool) (i : Nat) (C : Needed T) :
    Lossless g w (.satisfy l f) i C := by
  refine .orElse_of_disjoint (.bind (.item ..) fun _ a _ _ => ?_) (.expected ..)
    (.inl fun _ _ h => (Spec.not_expected h).elim)
  split
  · exact .pure ..
  · exact .empty ..

theorem Spec.satisfy_iff {l : Label} {f : T → Bool} {i j : Nat} {t : T} :
    Spec g (.satisfy l f) w i t j ↔ w[i]? = some t ∧ f t = true ∧ j = i + 1 := by
  simp only [Term.satisfy, Spec.orElse_iff, Spec.bind_iff, Spec.item_iff, Spec.not_expected,
    or_false]
  constructor
  · rintro ⟨u, m, ⟨hu, rfl⟩, h⟩
    split at h
    · next hf => obtain ⟨rfl, rfl, -⟩ := Spec.pure_iff.mp h; exact ⟨hu, hf, rfl⟩
    · exact (Spec.not_empty h).elim
  · rintro ⟨hw, hf, rfl⟩
    obtain ⟨hi, -⟩ := Array.getElem?_eq_some_iff.mp hw
    exact ⟨t, i + 1, ⟨hw, rfl⟩, by rw [ite_eq_left hf]; exact Spec.pure_iff.mpr ⟨rfl, rfl, hi⟩⟩

theorem Returns.satisfy_recoverable {l : Label} {f : T → Bool} {i : Nat}
    (h : ∀ t, w[i]? = some t → f t = false) :
    ∃ log, Returns g (.satisfy l f) w i (log, .recoverable) := by
  refine ⟨some (i, {l}), 0, ?_⟩
  have hj (x : Log) : Log.join none x = x := by cases x <;> rfl
  cases hw : w[i]? with
  | none => simp [run, runWith, Term.satisfy, hw, hj]
  | some t => simp [run, runWith, Term.satisfy, hw, h t hw, hj]

/-- **Completeness of `many`.** Let `D` be the positions where the text after `many p` may start.
It is enough that at every position from `i` on, `p` loses nothing that `many p` can continue
to `D`, consumes input whenever it succeeds, and fails recoverably at the positions in `D`. -/
theorem Lossless.many {p : Term T N A} {r : N (List A)} (hr : g _ r = .manyBody p (.rule r))
    {D : Nat → Prop} {i : Nat} (hi : i ≤ w.size)
    (hp : ∀ k, i ≤ k → k ≤ w.size →
      Lossless g w p k fun _ m => ∃ xs j, Spec g (.rule r) w m xs j ∧ D j)
    (consumes : ∀ k a, i ≤ k → k ≤ w.size → ¬ Spec g p w k a k)
    (follow : ∀ k, i ≤ k → k ≤ w.size → D k → ∃ log, Returns g p w k (log, .recoverable)) :
    Lossless g w (.rule r) i fun _ j => D j := by
  -- Every iteration leaves less input.
  induction hd : w.size - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    subst hd
    refine .rule (hr ▸ .orElse_of_disjoint (.bind ?_ fun log a m ha => ?_) (.pure ..) ?_)
    · refine (hp i (Nat.le_refl i) hi).anti fun a m ⟨ys, j, hs, hD⟩ => ?_
      obtain ⟨xs, j', hs, hj⟩ := Spec.bind_iff.mp hs
      obtain ⟨-, rfl, -⟩ := Spec.pure_iff.mp hj
      exact ⟨xs, _, hs, hD⟩
    · obtain ⟨him, hm⟩ := ha.bounds hi
      have hlt : i < m := Nat.lt_of_le_of_ne him fun e =>
        consumes i a (Nat.le_refl i) hi (by have := soundness hi ha; rwa [← e] at this)
      have hrec := ih (w.size - m) (by omega) hm (fun k hk => hp k (by omega))
        (fun k a hk => consumes k a (by omega)) (fun k hk => follow k (by omega)) rfl
      refine .bind (hrec.anti fun xs j ⟨ys, j', hs, hD⟩ => ?_) fun _ _ _ _ => .pure ..
      obtain ⟨-, rfl, -⟩ := Spec.pure_iff.mp hs
      exact hD
    · by_cases hD : D i
      · obtain ⟨log, h⟩ := follow i (Nat.le_refl i) hi hD
        exact .inr ⟨log, h.bind_recoverable _⟩
      · refine .inl fun b k hs hk => hD ?_
        obtain ⟨-, rfl, -⟩ := Spec.pure_iff.mp hs
        exact hk

/-! ## Examples

Two grammars with `many` satisfy the condition for every input. -/

section Examples

private def digit : Term Char N Char := .satisfy "digit" Char.isDigit
private def char (c : Char) : Term Char N Char := .satisfy c.toString (· == c)

private theorem char_recoverable {N : Type → Type} {g : Grammar Char N} {w : Array Char} {i : Nat}
    {c : Char} (h : w[i]? ≠ some c) : ∃ log, Returns g (char c) w i (log, .recoverable) :=
  Returns.satisfy_recoverable fun t ht => by simpa using fun e : t = c => h (e ▸ ht)

/-! ### Digits: `many digit` -/

private inductive DigitsRule : Type → Type
  | digits : DigitsRule (List Char)

private def digitsGrammar : Grammar Char DigitsRule
  | _, .digits => .manyBody digit (.rule .digits)

private theorem digits_lossless (w : Array Char) :
    Lossless digitsGrammar w (.rule .digits) 0 (.all w) := by
  refine .many (D := (· = w.size)) rfl (Nat.zero_le _) (fun k _ _ => .satisfy ..)
    (fun k a _ _ h => ?_) fun k _ _ hD => ?_
  · obtain ⟨-, -, h⟩ := Spec.satisfy_iff.mp h
    omega
  · exact Returns.satisfy_recoverable fun t ht => by simp [hD] at ht

/-- On every input, the parser of `many digit` finds every way to read the whole input. -/
theorem digits_complete (w : Array Char) (a : List Char) :
    (∃ log j, Returns digitsGrammar (.complete (.rule .digits)) w 0 (log, .success a j)) ↔
      Spec digitsGrammar (.rule .digits) w 0 a w.size :=
  (digits_lossless w).complete_iff (Nat.zero_le _) a

/-- The simplest condition already fails for `many digit` on "1". -/
example : ¬ Included digitsGrammar #['1'] (.rule .digits) 0 :=
  many_not_included rfl (Nat.zero_le _) (log := none) (a := '1') (j := 1) ⟨0, rfl⟩

/-! ### Balanced parentheses: `trees = many ('(' trees ')')`

Here the text after `trees` depends on where it is used: a `)` or the end of the input. -/

private inductive Tree where
  | node (children : List Tree)

private inductive TreeRule : Type → Type
  | trees : TreeRule (List Tree)

private def tree : Term Char TreeRule Tree :=
  .bind (char '(') fun _ => .bind (.rule .trees) fun ts => .bind (char ')') fun _ => .pure (.node ts)

private def treeGrammar : Grammar Char TreeRule
  | _, .trees => .manyBody tree (.rule .trees)

private theorem trees_lossless (w : Array Char) {i : Nat} (hi : i ≤ w.size) :
    Lossless treeGrammar w (.rule .trees) i fun _ j => w[j]? = some ')' ∨ j = w.size := by
  induction hd : w.size - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    subst hd
    refine .many (D := fun j => w[j]? = some ')' ∨ j = w.size) rfl hi (fun k hk hks => ?_)
      (fun k a _ _ h => ?_) fun k _ _ hD => ?_
    · refine .bind (.satisfy ..) fun _ _ m hm => ?_
      have hms := (hm.bounds hks).2
      obtain ⟨-, -, rfl⟩ := Spec.satisfy_iff.mp (soundness hks hm)
      -- The nested `trees` must stop before a `)`.
      refine .bind ((ih _ (by omega) hms rfl).anti fun ts j ⟨b, j', hs, _⟩ => ?_)
        fun _ _ _ _ => .bind (.satisfy ..) fun _ _ _ _ => .pure ..
      obtain ⟨c, _, hc, -⟩ := Spec.bind_iff.mp hs
      obtain ⟨hw, hc, -⟩ := Spec.satisfy_iff.mp hc
      exact .inl (by simpa [eq_of_beq hc] using hw)
    · obtain ⟨_, m, hc, h⟩ := Spec.bind_iff.mp h
      obtain ⟨-, -, rfl⟩ := Spec.satisfy_iff.mp hc
      have := h.bounds.1
      omega
    · obtain ⟨log, h⟩ : ∃ log, Returns treeGrammar (char '(') w k (log, .recoverable) :=
        char_recoverable (by rcases hD with h | h <;> simp [h])
      exact ⟨log, h.bind_recoverable _⟩

/-- On every input, the parser of `trees` finds every way to read the whole input. -/
theorem trees_complete (w : Array Char) (a : List Tree) :
    (∃ log j, Returns treeGrammar (.complete (.rule .trees)) w 0 (log, .success a j)) ↔
      Spec treeGrammar (.rule .trees) w 0 a w.size :=
  ((trees_lossless w (Nat.zero_le _)).anti fun _ _ => .inr).complete_iff (Nat.zero_le _) a

-- "(())()" is read to the end, as two trees.
#guard match run treeGrammar 9 (.complete (.rule .trees)) #['(', '(', ')', ')', '(', ')'] 0 with
  | some (_, .success ts 6) => ts.length == 2
  | _ => false

end Examples

private theorem Lossless.of_bind {p : Term T N A} {k : A → Term T N B} {i : Nat} {C : Needed B}
    (h : Lossless g w (.bind p k) i C) : Lossless g w p i (.before g w k C) := by
  cases h with
  | bind hp _ => exact hp

/-- The condition is not necessary. The choice in `(pure 0 ⊕ pure 1) >>= fun _ => pure 5` discards
a result, but this does not matter, because the results of both sides become the same. -/
theorem lossless_not_necessary :
    ∃ (t : Term Char NoRule Nat) (w : Array Char),
      (∀ a j, (∃ log, Returns noRules t w 0 (log, .success a j)) ↔ Spec noRules t w 0 a j) ∧
      ¬ Lossless noRules w t 0 (.all w) := by
  refine ⟨.bind (.orElse (.pure 0) (.pure 1)) fun _ => .pure 5, #[], fun a j => ?_, fun h => ?_⟩
  · refine ⟨fun ⟨_, h⟩ => soundness (Nat.zero_le _) h, fun h => ?_⟩
    have hj : j = 0 := by simpa using h.bounds.2
    obtain ⟨_, _, -, h⟩ := Spec.bind_iff.mp h
    obtain ⟨rfl, -⟩ := Spec.pure_iff.mp h
    subst hj
    exact ⟨_, 0, rfl⟩
  · have pure5 : Spec noRules (T := Char) (.pure 5) #[] 0 5 0 := ⟨0, rfl, rfl, Nat.le_refl _⟩
    have := h.of_bind.unique (a := 0) (b := 1) (j := 0) (k := 0)
      (Spec.orElse_iff.mpr (.inl ⟨0, rfl, rfl, Nat.le_refl _⟩)) ⟨5, 0, pure5, rfl⟩
      (Spec.orElse_iff.mpr (.inr ⟨0, rfl, rfl, Nat.le_refl _⟩)) ⟨5, 0, pure5, rfl⟩
    simp at this

end Sectio
