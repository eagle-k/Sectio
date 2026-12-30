import Sectio.Soundness

/-!
# Termination in general

A term can only diverge by calling rules forever. This file makes that precise, for every grammar,
including rules that call each other. The other theorems about termination are special cases of it,
or are about single combinators.

`Calls g w t i r j` says that running `t` at `i` runs the rule `r` at `j`. It follows the actual
run: the calls of `p >>= k` depend on the value that `p` returns, and those of `p ⊕ q` on whether
`p` fails recoverably.

Two conditions are both sufficient and necessary for a term to return:

- Every chain of calls ends (`Returns.iff_calls`).
- For every call that is reached, the chains of calls that stay at its position end
  (`Returns.iff_stays`).

Two conditions are easier to use, and only sufficient:

- At every position, the chains of calls that stay there end, for all rules (`Returns.of_stays`).
  This is also necessary if all rules have to return everywhere (`returns_everywhere_iff`).
- There is no left recursion (`Grammar.NoLeftRecursion.returns`). This is a condition on the grammar
  alone, so it covers every input.

It is enough to look at one position at a time, because a parser never goes backwards, and the
input is finite.
-/

namespace Sectio

variable {T : Type} {N : Type → Type} {A B : Type} {g : Grammar T N} {w : Array T}

/-! ## Calls -/

/-- Running `t` at `i` runs the rule `r` at `j`. Calls inside other rules do not count. -/
inductive Calls (g : Grammar T N) (w : Array T) :
    {A : Type} → Term T N A → Nat → (Σ B, N B) → Nat → Prop where
  | rule {A : Type} {r : N A} {i : Nat} : Calls g w (.rule r) i ⟨A, r⟩ i
  | bind_left {A B : Type} {p : Term T N A} {k : A → Term T N B} {i j : Nat} {r : Σ B, N B}
      (h : Calls g w p i r j) : Calls g w (.bind p k) i r j
  | bind_right {A B : Type} {p : Term T N A} {k : A → Term T N B} {i m j : Nat} {r : Σ B, N B}
      {log : Log} {a : A} (hp : Returns g p w i (log, .success a m)) (h : Calls g w (k a) m r j) :
      Calls g w (.bind p k) i r j
  | orElse_left {A : Type} {p q : Term T N A} {i j : Nat} {r : Σ B, N B}
      (h : Calls g w p i r j) : Calls g w (.orElse p q) i r j
  | orElse_right {A : Type} {p q : Term T N A} {i j : Nat} {r : Σ B, N B} {log : Log}
      (hp : Returns g p w i (log, .recoverable)) (h : Calls g w q i r j) :
      Calls g w (.orElse p q) i r j
  | quiet {A : Type} {p : Term T N A} {i j : Nat} {r : Σ B, N B}
      (h : Calls g w p i r j) : Calls g w (.quiet p) i r j
  | label {A : Type} {l : Label} {p : Term T N A} {i j : Nat} {r : Σ B, N B}
      (h : Calls g w p i r j) : Calls g w (.label l p) i r j

/-- The rule and position `c` calls `c'`. The callee comes first, so that `Acc (CalledFrom g w) c`
says that every chain of calls from `c` ends. -/
def CalledFrom (g : Grammar T N) (w : Array T) (c' c : (Σ A, N A) × Nat) : Prop :=
  Calls g w (g _ c.1.2) c.2 c'.1 c'.2

/-- A call never goes backwards, and stays inside the input. -/
theorem Calls.bounds {t : Term T N A} {i j : Nat} {r : Σ B, N B} (hi : i ≤ w.size)
    (h : Calls g w t i r j) : i ≤ j ∧ j ≤ w.size := by
  induction h with
  | rule => exact ⟨Nat.le_refl _, hi⟩
  | bind_right hp _ ih =>
    have ⟨him, hm⟩ := hp.bounds hi
    exact ⟨Nat.le_trans him (ih hm).1, (ih hm).2⟩
  | bind_left _ ih | orElse_left _ ih | orElse_right _ _ ih | quiet _ ih | label _ ih => exact ih hi

/-! ## One term -/

/-- **A term returns if its calls do.** Terms diverge only through the rules they call. -/
theorem Returns.of_calls {t : Term T N A} {i : Nat}
    (h : ∀ r j, Calls g w t i r j → ∃ x, Returns g (.rule r.2) w j x) :
    ∃ x, Returns g t w i x := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  induction t generalizing i with
  | pure a => exact ⟨_, 0, rfl⟩
  | empty => exact ⟨_, 0, rfl⟩
  | abort => exact ⟨_, 0, rfl⟩
  | expected l => exact ⟨_, 0, rfl⟩
  | item => simp only [← hρ, runWith]; split <;> exact ⟨_, rfl⟩
  | position => exact ⟨_, 0, rfl⟩
  | bind p k ihp ihk =>
    obtain ⟨⟨log, o⟩, hp⟩ := ihp fun r j hr => h r j (.bind_left hr)
    cases o with
    | success a m =>
      obtain ⟨x, hk⟩ := ihk a fun r j hr => h r j (.bind_right hp hr)
      rw [← hρ] at hp hk
      simp [← hρ, runWith, hp, hk]
    | recoverable => rw [← hρ] at hp; simp [← hρ, runWith, hp]
    | committed => rw [← hρ] at hp; simp [← hρ, runWith, hp]
  | orElse p q ihp ihq =>
    obtain ⟨⟨log, o⟩, hp⟩ := ihp fun r j hr => h r j (.orElse_left hr)
    cases o with
    | success a m => rw [← hρ] at hp; simp [← hρ, runWith, hp]
    | recoverable =>
      obtain ⟨x, hq⟩ := ihq fun r j hr => h r j (.orElse_right hp hr)
      rw [← hρ] at hp hq
      simp [← hρ, runWith, hp, hq]
    | committed => rw [← hρ] at hp; simp [← hρ, runWith, hp]
  | quiet p ih =>
    obtain ⟨x, hp⟩ := ih fun r j hr => h r j (.quiet hr)
    rw [← hρ] at hp
    simp [← hρ, runWith, hp]
  | label l p ih =>
    obtain ⟨x, hp⟩ := ih fun r j hr => h r j (.label hr)
    rw [← hρ] at hp
    simp [← hρ, runWith, hp]
  | rule r => exact h _ _ .rule

/-- If a term returns after `n` unfoldings, so do the rules it calls. -/
theorem Calls.exists_runRules {n : Nat} {t : Term T N A} {i j : Nat} {r : Σ B, N B}
    {x : Log × Outcome A} (hr : Calls g w t i r j) (h : run g n t w i = some x) :
    ∃ y, runRules g n _ r.2 w j = some y := by
  induction hr with
  | rule => exact ⟨x, h⟩
  | @bind_left _ _ p _ i _ _ _ ih =>
    cases hp : run g n p w i with
    | none => simp only [run] at hp h; simp [runWith, hp] at h
    | some y => exact ih hp
  | @bind_right _ _ p k i m _ _ _ a hp _ ih =>
    cases hp' : run g n p w i with
    | none => simp only [run] at hp' h; simp [runWith, hp'] at h
    | some y =>
      obtain rfl := Returns.unique ⟨n, hp'⟩ hp
      cases hk : run g n (k a) w m with
      | none => simp only [run] at hp' hk h; simp [runWith, hp', hk] at h
      | some z => exact ih hk
  | @orElse_left _ p _ i _ _ _ ih =>
    cases hp : run g n p w i with
    | none => simp only [run] at hp h; simp [runWith, hp] at h
    | some y => exact ih hp
  | @orElse_right _ p q i _ _ _ hp _ ih =>
    cases hp' : run g n p w i with
    | none => simp only [run] at hp' h; simp [runWith, hp'] at h
    | some y =>
      obtain rfl := Returns.unique ⟨n, hp'⟩ hp
      cases hq : run g n q w i with
      | none => simp only [run] at hp' hq h; simp [runWith, hp', hq] at h
      | some z => exact ih hq
  | quiet _ ih | label _ ih =>
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h
    exact ih hy

/-- **A term returns exactly if its calls do.** -/
theorem Returns.iff_calls_return {t : Term T N A} {i : Nat} :
    (∃ x, Returns g t w i x) ↔
      ∀ r j, Calls g w t i r j → ∃ x, Returns g (.rule r.2) w j x :=
  ⟨fun ⟨_, n, h⟩ _ _ hr => let ⟨y, hy⟩ := hr.exists_runRules h; ⟨y, n, hy⟩, Returns.of_calls⟩

/-! ## Chains of calls -/

/-- A rule returns exactly if every chain of calls from it ends. -/
theorem Returns.rule_iff_acc {r : Σ A, N A} {i : Nat} :
    (∃ x, Returns g (.rule r.2) w i x) ↔ Acc (CalledFrom g w) (r, i) := by
  constructor
  · rintro ⟨x, n, h⟩
    -- A callee needs fewer unfoldings than its caller.
    induction n generalizing r i with
    | zero => simp [run, runWith, runRules] at h
    | succ n ih =>
      refine ⟨_, fun ⟨r', j⟩ hr => ?_⟩
      obtain ⟨y, hy⟩ := Calls.exists_runRules hr h
      exact ih y hy
  · intro h
    generalize hc : (r, i) = c at h
    induction h generalizing r i with
    | intro c _ ih =>
      subst hc
      simp only [Returns.rule_iff]
      exact Returns.of_calls fun r' j hr => ih (r', j) hr rfl

/-- **Termination, exactly.** A term returns if and only if every chain of calls from it ends. -/
theorem Returns.iff_calls {t : Term T N A} {i : Nat} :
    (∃ x, Returns g t w i x) ↔ ∀ r j, Calls g w t i r j → Acc (CalledFrom g w) (r, j) := by
  rw [Returns.iff_calls_return]
  simp only [← Returns.rule_iff_acc]

/-- **Divergence, exactly.** A term diverges if and only if there is an endless chain of calls:
the term calls `c 0`, and every `c n` calls `c (n + 1)`. -/
theorem diverges_iff_chain {t : Term T N A} {i : Nat} :
    (∀ x, ¬ Returns g t w i x) ↔ ∃ c : Nat → (Σ A, N A) × Nat,
      Calls g w t i (c 0).1 (c 0).2 ∧ ∀ n, CalledFrom g w (c (n + 1)) (c n) := by
  classical
  constructor
  · intro h
    obtain ⟨r, j, hr, hc⟩ :
        ∃ r j, Calls g w t i r j ∧ ¬ Acc (CalledFrom g w) (r, j) := by
      false_or_by_contra
      rename_i hn
      obtain ⟨x, hx⟩ := Returns.iff_calls.mpr fun r j hr =>
        Classical.byContradiction fun hc => hn ⟨r, j, hr, hc⟩
      exact h x hx
    -- A call whose chains do not all end has a callee with the same property.
    have next (c : { c // ¬ Acc (CalledFrom g w) c }) :
        ∃ c' : { c // ¬ Acc (CalledFrom g w) c }, CalledFrom g w c' c :=
      Classical.byContradiction fun hn => c.2 ⟨_, fun c' hc' =>
        Classical.byContradiction fun hc => hn ⟨⟨c', hc⟩, hc'⟩⟩
    let c (n : Nat) : { c // ¬ Acc (CalledFrom g w) c } :=
      n.rec ⟨(r, j), hc⟩ fun _ c => (next c).choose
    exact ⟨fun n => (c n).1, hr, fun n => (next (c n)).choose_spec⟩
  · rintro ⟨c, h₀, hc⟩ x hx
    have h := Returns.iff_calls.mp ⟨x, hx⟩ _ _ h₀
    suffices ∀ c₀, Acc (CalledFrom g w) c₀ → ∀ n, c n ≠ c₀ from this _ h 0 rfl
    intro c₀ h
    induction h with
    | intro _ _ ih => rintro n rfl; exact ih _ (hc n) (n + 1) rfl

/-! ## Chains of calls at one position -/

/-- At the position `k`, the rule `r` calls `r'` without having consumed input. -/
def Stays (g : Grammar T N) (w : Array T) (k : Nat) (r' r : Σ A, N A) : Prop :=
  Calls g w (g _ r.2) k r' k

/-- Running `t` at `i` runs the rule `r` at `j`, directly or inside other rules. -/
inductive Reaches (g : Grammar T N) (w : Array T) {A : Type} (t : Term T N A) (i : Nat) :
    (Σ A, N A) → Nat → Prop where
  | call {r : Σ A, N A} {j : Nat} (h : Calls g w t i r j) : Reaches g w t i r j
  | next {r r' : Σ A, N A} {j k : Nat} (h : Reaches g w t i r j) (h' : Calls g w (g _ r.2) j r' k) :
      Reaches g w t i r' k

theorem Reaches.bounds {t : Term T N A} {i j : Nat} {r : Σ B, N B} (hi : i ≤ w.size)
    (h : Reaches g w t i r j) : i ≤ j ∧ j ≤ w.size := by
  induction h with
  | call h => exact h.bounds hi
  | next _ h' ih => have := h'.bounds ih.2; omega

/-- **Termination, one position at a time.** A term returns if and only if, for every call that it
reaches, the chains of calls that stay at that position end. -/
theorem Returns.iff_stays {t : Term T N A} {i : Nat} (hi : i ≤ w.size) :
    (∃ x, Returns g t w i x) ↔ ∀ r j, Reaches g w t i r j → Acc (Stays g w j) r := by
  constructor
  · intro h r j hr
    have h : Acc (CalledFrom g w) (r, j) := by
      induction hr with
      | call hr => exact Returns.iff_calls.mp h _ _ hr
      | next _ hr ih => exact ih.inv hr
    exact InvImage.accessible (r := CalledFrom g w) (fun r => (r, j)) h
  · intro h
    refine Returns.iff_calls.mpr fun r j hr => ?_
    replace hr := Reaches.call hr
    -- A call that moves on leaves less input. The others stay, and their chains end.
    induction hd : w.size - j using Nat.strongRecOn generalizing r j with
    | ind d ih =>
      subst hd
      have hs := h r j hr
      induction hs with
      | intro r _ ihr =>
        refine ⟨_, fun ⟨r', k⟩ hc => ?_⟩
        have hr' := hr.next hc
        have ⟨hjk, hk⟩ := Calls.bounds (hr.bounds hi).2 hc
        rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
        · exact ih (w.size - k) (by simp only at hk hlt ⊢; omega) r' k hr' rfl
        · exact ihr r' hc hr'

/-- **Termination, the simple condition.** Every term returns if, at every position from the start
on, the chains of calls that stay there end. This is not necessary for a single term, because it
also restricts rules and positions that the term never reaches (see the examples). -/
theorem Returns.of_stays {t : Term T N A} {i : Nat} (hi : i ≤ w.size)
    (h : ∀ k, i ≤ k → k ≤ w.size → WellFounded (Stays g w k)) : ∃ x, Returns g t w i x :=
  (Returns.iff_stays hi).mpr fun r j hr =>
    have ⟨hij, hj⟩ := hr.bounds hi
    (h j hij hj).apply r

/-- The simple condition is also necessary if every rule has to return at every position. -/
theorem returns_everywhere_iff :
    (∀ A (r : N A) i, i ≤ w.size → ∃ x, Returns g (.rule r) w i x) ↔
      ∀ k, k ≤ w.size → WellFounded (Stays g w k) :=
  ⟨fun h k hk => ⟨fun r => (Returns.iff_stays hk).mp (h _ r.2 k hk) r k (.call .rule)⟩,
    fun h _ _ _ hi => Returns.of_stays hi fun k _ hk => h k hk⟩

/-! ## A condition on the grammar alone

`Stays` still depends on the input. The following condition does not. It covers all terms, including
`>>=`: whatever value `p` may return without consuming input, the calls of `k` count.
For terms without `>>=`, it implies `AppTerm.LeftCalls` in `Sectio.LL1`, which ignores the values. -/

/-- `t` may return `a` without consuming input, given what the rules may return in this way.
The tokens are not looked at, so this may contain too much. -/
def Term.Nullable (ν : ∀ {A}, N A → A → Prop) {A : Type} : Term T N A → A → Prop
  | .pure b, a => a = b
  | .empty, _ | .abort, _ | .expected _, _ | .item, _ => False
  | .position, _ => True
  | .bind p k, b => ∃ a, p.Nullable ν a ∧ (k a).Nullable ν b
  | .orElse p q, a => p.Nullable ν a ∨ q.Nullable ν a
  | .quiet p, a | .label _ p, a => p.Nullable ν a
  | .rule r, a => ν r a

/-- `t` may call the rule `r` without having consumed input. Calls inside other rules do not
count. -/
def Term.LeftCalls (ν : ∀ {A}, N A → A → Prop) {A : Type} : Term T N A → (Σ B, N B) → Prop
  | .pure _, _ | .empty, _ | .abort, _ | .expected _, _ | .item, _ | .position, _ => False
  | .bind p k, r => p.LeftCalls ν r ∨ ∃ a, p.Nullable ν a ∧ (k a).LeftCalls ν r
  | .orElse p q, r => p.LeftCalls ν r ∨ q.LeftCalls ν r
  | .quiet p, r | .label _ p, r => p.LeftCalls ν r
  | .rule r', r => r = ⟨_, r'⟩

/-- `ν` contains every value that a rule may return without consuming input. It may contain more. -/
def Grammar.CoversNullable (g : Grammar T N) (ν : ∀ {A}, N A → A → Prop) : Prop :=
  ∀ {A} (r : N A) a, (g A r).Nullable ν a → ν r a

/-- Chains of calls without consuming input always end. -/
def Grammar.NoLeftRecursion (g : Grammar T N) (ν : ∀ {A}, N A → A → Prop) : Prop :=
  WellFounded fun r' r : Σ A, N A => (g _ r.2).LeftCalls ν r'

/-- It is enough to number the rules so that every call without consuming input goes to a rule with
a smaller number. -/
theorem Grammar.NoLeftRecursion.of_rank {ν : ∀ {A}, N A → A → Prop} (rank : ∀ {A}, N A → Nat)
    (h : ∀ {A} (r : N A) r', (g A r).LeftCalls ν r' → rank r'.2 < rank r) :
    g.NoLeftRecursion ν :=
  Subrelation.wf (fun {_ r} hr => h r.2 _ hr)
    (InvImage.wf (fun r : Σ A, N A => rank r.2) Nat.lt_wfRel.wf)

section Static

variable {ν : ∀ {A}, N A → A → Prop}

/-- `Nullable` contains every result that consumes no input. -/
theorem Spec.nullable (hν : g.CoversNullable ν) {t : Term T N A} {i : Nat} {a : A}
    (h : Spec g t w i a i) : t.Nullable ν a := by
  obtain ⟨n, h⟩ := h
  induction n generalizing A with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    induction t with
    | pure b => exact h.1
    | empty => exact h.elim
    | abort => exact h.elim
    | expected l => exact h.elim
    | item => have := h.2; omega
    | position => trivial
    | bind p k ihp ihk =>
      obtain ⟨b, m, hp, hk⟩ := h
      -- If both together stop where they started, then so does each of them.
      obtain rfl : m = i := Nat.le_antisymm (Spec.bounds ⟨_, hk⟩).1 (Spec.bounds ⟨_, hp⟩).1
      exact ⟨b, ihp hp, ihk b hk⟩
    | orElse p q ihp ihq => exact h.imp ihp ihq
    | quiet p ihp => exact ihp h
    | label l p ihp => exact ihp h
    | rule r =>
      first
      | exact h.elim
      | exact hν r _ (ih h)

/-- `LeftCalls` contains every call without consuming input, whatever the input is. -/
theorem Calls.leftCalls (hν : g.CoversNullable ν) {t : Term T N A} {i j : Nat} {r : Σ B, N B}
    (hi : i ≤ w.size) (h : Calls g w t i r j) (hj : j = i) : t.LeftCalls ν r := by
  induction h with
  | rule => rfl
  | bind_left _ ih => exact .inl (ih hi hj)
  | bind_right hp h ih =>
    have ⟨him, hm⟩ := hp.bounds hi
    have := (h.bounds hm).1
    obtain rfl := Nat.le_antisymm him (by omega)
    exact .inr ⟨_, (soundness hi hp).nullable hν, ih hi hj⟩
  | orElse_left _ ih => exact .inl (ih hi hj)
  | orElse_right _ _ ih => exact .inr (ih hi hj)
  | quiet _ ih | label _ ih => exact ih hi hj

/-- **Termination from the grammar alone.** Without left recursion, every term returns, on every
input. This is not necessary (see the examples). -/
theorem Grammar.NoLeftRecursion.returns (hν : g.CoversNullable ν) (hl : g.NoLeftRecursion ν)
    (t : Term T N A) (w : Array T) {i : Nat} (hi : i ≤ w.size) : ∃ x, Returns g t w i x :=
  Returns.of_stays hi fun _ _ hk => Subrelation.wf (fun hr => Calls.leftCalls hν hk hr rfl) hl

end Static

/-! ## Special cases -/

/-- Without rule names, every term returns: divergence only comes from recursion. -/
theorem noRules_returns (t : Term T NoRule A) (w : Array T) (i : Nat) :
    ∃ x, Returns noRules t w i x :=
  Returns.of_calls fun r _ _ => nomatch r.2

/-- **Loops.** Suppose that at every position from `i` on, the rule `r` calls itself only after
consuming input, and that its other calls return. Then it returns at `i`. -/
theorem Returns.of_loop {r : N A} {i : Nat} (hi : i ≤ w.size)
    (h : ∀ k, i ≤ k → k ≤ w.size → ∀ r' j, Calls g w (g _ r) k r' j →
      (r' = ⟨A, r⟩ ∧ j ≠ k) ∨ ∃ x, Returns g (.rule r'.2) w j x) :
    ∃ x, Returns g (.rule r) w i x := by
  refine (Returns.rule_iff_acc (r := ⟨A, r⟩)).mpr ?_
  induction hd : w.size - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    subst hd
    refine ⟨_, fun ⟨r', j⟩ hr => ?_⟩
    have ⟨hij, hj⟩ := Calls.bounds hi hr
    rcases h i (Nat.le_refl i) hi r' j hr with ⟨rfl, hne⟩ | h'
    · simp only at hij hj
      exact ih (w.size - j) (by omega) hj (fun k hk => h k (Nat.le_trans hij hk)) rfl
    · exact Returns.rule_iff_acc.mp h'

/-- **Termination of `many`.** If `p` returns at every position from `i` on, and never succeeds
without consuming input there, `many p` returns at `i`. -/
theorem many_terminates {p : Term T N A} {r : N (List A)}
    (hr : g _ r = .manyBody p (.rule r)) {i : Nat} (hi : i ≤ w.size)
    (hp : ∀ k, i ≤ k → k ≤ w.size →
      ∃ log o, Returns g p w k (log, o) ∧ ∀ a, o ≠ .success a k) :
    ∃ x, Returns g (.rule r) w i x := by
  refine Returns.of_loop hi fun k hik hk r' j h => ?_
  obtain ⟨log, o, hq, hne⟩ := hp k hik hk
  rw [hr] at h
  cases h with
  | orElse_right _ h => cases h
  | orElse_left h =>
    cases h with
    | bind_left h => exact .inr (Returns.iff_calls_return.mp ⟨_, hq⟩ _ _ h)
    | bind_right hq' h =>
      cases h with
      | bind_right _ h => cases h
      | bind_left h =>
        cases h
        exact .inl ⟨rfl, fun e => hne _ (e ▸ (Prod.mk.inj (hq.unique hq')).2)⟩

/-! ## Examples -/

section Examples

private inductive Rule : Type → Type
  | digits : Rule (List Char)
  | loop : Rule Unit

private def digit : Term Char Rule Char := .satisfy "digit" Char.isDigit

private def grammar : Grammar Char Rule
  | _, .digits => .manyBody digit (.rule .digits)
  | _, .loop => .rule .loop

/-- Repeating `digit` returns on every input, because `digit` consumes a character. -/
private theorem digits_returns (w : Array Char) (i : Nat) (hi : i ≤ w.size) :
    ∃ x, Returns grammar (.rule .digits) w i x := by
  refine many_terminates rfl hi fun k _ _ => ?_
  cases hw : w[k]? with
  | none =>
    exact ⟨_, .recoverable, ⟨0, by simp [run, runWith, digit, Term.satisfy, hw]; rfl⟩, by simp⟩
  | some c =>
    cases hc : c.isDigit with
    | false =>
      exact ⟨_, .recoverable,
        ⟨0, by simp [run, runWith, digit, Term.satisfy, hw, hc]; rfl⟩, by simp⟩
    | true =>
      exact ⟨_, .success c (k + 1),
        ⟨0, by simp [run, runWith, digit, Term.satisfy, hw, hc]; rfl⟩, by simp⟩

/-- `loop` calls itself forever. -/
example (w : Array Char) (i : Nat) (x) : ¬ Returns grammar (.rule .loop) w i x :=
  have h : Calls grammar w (.rule .loop) i ⟨Unit, .loop⟩ i := .rule
  (diverges_iff_chain (g := grammar) (w := w)).mpr ⟨fun _ => (⟨Unit, .loop⟩, i), h, fun _ => h⟩ x

private theorem not_acc_of_self {α : Type 1} {R : α → α → Prop} {a : α} (h : R a a) :
    ¬ Acc R a := fun hc => by
  induction hc with
  | intro a _ ih => exact ih a h h

/-- The condition of `Returns.of_stays` is not necessary: `digits` returns on every input, but the
condition fails, because it also restricts `loop`, which `digits` never calls. -/
example (w : Array Char) : (∃ x, Returns grammar (.rule .digits) w 0 x) ∧
    ¬ WellFounded (Stays grammar w 0) :=
  ⟨digits_returns w 0 (Nat.zero_le _), fun h =>
    not_acc_of_self (a := ⟨Unit, Rule.loop⟩) Calls.rule (h.apply _)⟩

private inductive HiddenRule : Type → Type
  | hidden : HiddenRule Unit

/-- `hidden = pure () ⊕ hidden` would call itself only if `pure ()` failed. -/
private def hiddenGrammar : Grammar Char HiddenRule
  | _, .hidden => .orElse (.pure ()) (.rule .hidden)

/-- `Grammar.NoLeftRecursion` is not necessary, even if every rule returns on every input. It counts
the call in `hidden`, because it does not know that `pure ()` never fails. -/
theorem noLeftRecursion_not_necessary : ∃ (N : Type → Type) (g : Grammar Char N),
    (∀ A (r : N A) w i, ∃ x, Returns g (.rule r) w i x) ∧
      ∀ ν : ∀ {A}, N A → A → Prop, ¬ g.NoLeftRecursion ν :=
  ⟨HiddenRule, hiddenGrammar, fun _ .hidden _ _ => ⟨_, 1, rfl⟩, fun _ h =>
    not_acc_of_self (a := ⟨Unit, HiddenRule.hidden⟩) (.inr rfl) (h.apply _)⟩

end Examples

end Sectio
