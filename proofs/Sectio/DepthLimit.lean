import Sectio.Termination

/-!
# Recursion with a limited depth

`recursiveUpTo n f` in F# is `f (f (… (must (expected l))))`, where `f` is applied `n + 1` times.
Unless it commits, it returns the same as the recursion without a limit, including the log
(`Returns.of_limit`).

This would be false for an arbitrary function `f` on terms or parsers, which could look at its
argument and do something else at the deepest level. So `f` is given as the body of a rule. The
argument of `f` is a rule name, and applying `f` to the next level renames the rules in the body.

Only the rules selected by `counted` use up a level. For `recursiveUpTo`, this is the one rule that
stands for the argument of `f`. The other rules, such as the ones for `many`, may be unfolded
without limit in every level.
-/

namespace Sectio

variable {T : Type} {N : Type → Type} {A : Type}

/-! ## The limited grammar -/

/-- A rule name with the number of levels that are left. -/
abbrev Leveled (N : Type → Type) (A : Type) : Type := Nat × N A

/-- Gives `d` levels to every rule name in the term. -/
def Term.at (d : Nat) {A : Type} : Term T N A → Term T (Leveled N) A
  | .pure a => .pure a
  | .empty => .empty
  | .abort => .abort
  | .expected l => .expected l
  | .item => .item
  | .position => .position
  | .bind p k => .bind (p.at d) fun a => (k a).at d
  | .orElse p q => .orElse (p.at d) (q.at d)
  | .quiet p => .quiet (p.at d)
  | .label l p => .label l (p.at d)
  | .rule r => .rule (d, r)

/-- Every counted rule uses up one level, and fails with a committed failure if none is left. -/
def Grammar.limit (g : Grammar T N) (counted : ∀ A, N A → Bool) (l : Label) :
    Grammar T (Leveled N) := fun A (d, r) =>
  if counted A r then
    match d with
    | 0 => .must (.expected l)
    | d + 1 => (g A r).at d
  else (g A r).at d

/-- `recursiveUpTo n f` in the grammar `g.limit counted l`, where `f` is the body of the counted
rule `r`. The rule at level `d` is `f` applied `d` times, see `Returns.limit_zero` and
`Returns.limit_succ`. -/
def Term.recursiveUpTo (n : Nat) (r : N A) : Term T (Leveled N) A := .rule (n + 1, r)

variable {g : Grammar T N} {counted : ∀ A, N A → Bool} {l : Label}

/-- If no level is left, a counted rule is `must (expected l)`. -/
theorem Returns.limit_zero {r : N A} (hr : counted A r) (w : Array T) (i : Nat)
    (x : Log × Outcome A) :
    Returns (g.limit counted l) (.rule (0, r)) w i x ↔
      Returns (g.limit counted l) (.must (.expected l)) w i x := by
  rw [Returns.rule_iff]; simp [Grammar.limit, hr]

/-- Otherwise, it is its body with one level less. -/
theorem Returns.limit_succ {r : N A} (hr : counted A r) (d : Nat) (w : Array T) (i : Nat)
    (x : Log × Outcome A) :
    Returns (g.limit counted l) (.rule (d + 1, r)) w i x ↔
      Returns (g.limit counted l) ((g A r).at d) w i x := by
  rw [Returns.rule_iff]; simp [Grammar.limit, hr]

/-! ## The parser -/

/-- If the limit can be dropped from the rule names, it can be dropped from every term. -/
theorem runWith_of_at {ρ : ∀ A, Leveled N A → Parser T A} {π : ∀ A, N A → Parser T A} {d : Nat}
    (hρπ : ∀ A (r : N A) w i log o, o ≠ .committed →
      ρ A (d, r) w i = some (log, o) → π A r w i = some (log, o))
    {t : Term T N A} {w : Array T} {i : Nat} {log : Log} {o : Outcome A}
    (ho : o ≠ .committed) (h : runWith ρ (t.at d) w i = some (log, o)) :
    runWith π t w i = some (log, o) := by
  induction t generalizing i log with
  | pure a => exact h
  | empty => exact h
  | abort => exact h
  | expected l => exact h
  | item => exact h
  | position => exact h
  | bind p k ihp ihk =>
    simp only [runWith, Term.at] at h ⊢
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
    simp only [runWith, Term.at] at h ⊢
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
    simp [runWith, ih ho hp]
  | label l p ih =>
    obtain ⟨⟨log₁, o₁⟩, hp, heq⟩ := Option.map_eq_some_iff.mp h
    cases log₁ <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp [runWith, ih ho hp])
  | rule r => exact hρπ _ r _ _ _ _ ho h

theorem runRules_of_limit (n : Nat) :
    ∀ d A (r : N A) w i log o, o ≠ .committed →
      runRules (g.limit counted l) n A (d, r) w i = some (log, o) →
      runRules g n A r w i = some (log, o) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [runRules] at h
  | succ n ih =>
    intro d A r w i log o ho h
    simp only [runRules, Grammar.limit] at h ⊢
    split at h
    · split at h
      · simp only [Term.must, runWith, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact absurd h.2.symm ho
      · exact runWith_of_at (ih _) ho h
    · exact runWith_of_at (ih _) ho h

/-- **The limit changes nothing unless the parser commits.** For every number of levels, a result
other than a committed failure is also the result without the limit, and so is its log. -/
theorem Returns.of_limit {d : Nat} {t : Term T N A} {w : Array T} {i : Nat} {log : Log}
    {o : Outcome A} (ho : o ≠ .committed)
    (h : Returns (g.limit counted l) (t.at d) w i (log, o)) : Returns g t w i (log, o) :=
  let ⟨n, h⟩ := h
  ⟨n, runWith_of_at (runRules_of_limit n d) ho h⟩

/-- `Returns.of_limit` for `recursiveUpTo`. -/
theorem Returns.of_recursiveUpTo {n : Nat} {r : N A} {w : Array T} {i : Nat} {log : Log}
    {o : Outcome A} (ho : o ≠ .committed)
    (h : Returns (g.limit counted l) (.recursiveUpTo n r) w i (log, o)) :
    Returns g (.rule r) w i (log, o) :=
  Returns.of_limit (t := .rule r) ho h

/-- If the rule names keep their results under the limit, then so does every term. -/
theorem runWith_at {ρ : ∀ A, Leveled N A → Parser T A} {π : ∀ A, N A → Parser T A} {d : Nat}
    (hπρ : ∀ A (r : N A) w i x, π A r w i = some x → ρ A (d, r) w i = some x)
    {t : Term T N A} {w : Array T} {i : Nat} {x : Log × Outcome A}
    (h : runWith π t w i = some x) : runWith ρ (t.at d) w i = some x := by
  have hat : ∀ {A} (t : Term T N A) i, runWith ρ (t.at d) w i
      = runWith (fun A r => ρ A (d, r)) t w i := by
    intro A t
    induction t with
    | bind p k ihp ihk => intro i; simp only [runWith, Term.at, ihp, ihk]
    | orElse p q ihp ihq => intro i; simp only [runWith, Term.at, ihp, ihq]
    | quiet p ih => intro i; simp only [runWith, Term.at, ih]
    | label l p ih => intro i; simp only [runWith, Term.at, ih]
    | _ => intro i; rfl
  rw [hat]
  exact runWith_mono hπρ h

theorem runRules_limit (n : Nat) :
    ∀ d, n ≤ d → ∀ A (r : N A) w i x, runRules g n A r w i = some x →
      runRules (g.limit counted l) n A (d, r) w i = some x := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; simp [runRules] at h
  | succ n ih =>
    intro d hd A r w i x h
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [runRules, Grammar.limit] at h ⊢
    split
    · exact runWith_at (ih d (by omega)) h
    · exact runWith_at (ih (d + 1) (by omega)) h

/-- **A limit that is large enough changes nothing at all.** If the parser without the limit
returns, then it returns the same with every limit from some number of levels on. This includes
committed failures. The number depends on the input. -/
theorem Returns.exists_limit {t : Term T N A} {w : Array T} {i : Nat} {x : Log × Outcome A}
    (h : Returns g t w i x) :
    ∃ m, ∀ d, m ≤ d → Returns (g.limit counted l) (t.at d) w i x :=
  let ⟨n, h⟩ := h
  ⟨n, fun d hd => ⟨n, runWith_at (runRules_limit n d hd) h⟩⟩

/-! ## The relation

According to `Spec`, `must (expected l)` has no results. So the limited relations are contained in
the unlimited one, and their union is the unlimited one. -/

theorem specWith_at {σ : ∀ A, Leveled N A → Rel T A} {d : Nat} {t : Term T N A} {w : Array T}
    {i j : Nat} {a : A} :
    specWith σ (t.at d) w i a j ↔ specWith (fun A r => σ A (d, r)) t w i a j := by
  induction t generalizing i j with
  | bind p k ihp ihk => simp only [specWith, Term.at, ihp, ihk]
  | orElse p q ihp ihq => simp only [specWith, Term.at, ihp, ihq]
  | quiet p ih => exact ih
  | label l p ih => exact ih
  | _ => exact .rfl

theorem specRules_of_limit (n : Nat) :
    ∀ d A (r : N A) w i a j, specRules (g.limit counted l) n A (d, r) w i a j →
      specRules g n A r w i a j := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro d A r w i a j h
    simp only [specRules, Grammar.limit] at h ⊢
    split at h
    · split at h
      · exact (h.elim id id).elim
      · exact specWith_mono (ih _) (specWith_at.mp h)
    · exact specWith_mono (ih _) (specWith_at.mp h)

theorem specRules_limit (n : Nat) :
    ∀ d, n ≤ d → ∀ A (r : N A) w i a j, specRules g n A r w i a j →
      specRules (g.limit counted l) n A (d, r) w i a j := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro d hd A r w i a j h
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [specRules, Grammar.limit] at h ⊢
    split
    · exact specWith_at.mpr (specWith_mono (ih d (by omega)) h)
    · exact specWith_at.mpr (specWith_mono (ih (d + 1) (by omega)) h)

/-- Every result that is allowed with the limit is allowed without it. -/
theorem Spec.of_limit {d : Nat} {t : Term T N A} {w : Array T} {i j : Nat} {a : A}
    (h : Spec (g.limit counted l) (t.at d) w i a j) : Spec g t w i a j :=
  let ⟨n, h⟩ := h
  ⟨n, specWith_mono (specRules_of_limit n d) (specWith_at.mp h)⟩

/-- The relation without the limit is the union of the relations for all numbers of levels. -/
theorem Spec.iff_exists_limit {t : Term T N A} {w : Array T} {i j : Nat} {a : A} :
    Spec g t w i a j ↔ ∃ d, Spec (g.limit counted l) (t.at d) w i a j :=
  ⟨fun ⟨n, h⟩ => ⟨n, n, specWith_at.mpr (specWith_mono (specRules_limit n n (Nat.le_refl n)) h)⟩,
    fun ⟨_, h⟩ => h.of_limit⟩

/-! ## Termination

A chain of calls uses up a level whenever it goes through a counted rule. So only the chains of the
other rules have to end. The counted rules may even be left-recursive. -/

section Termination

variable {ν : ∀ {A}, N A → A → Prop}

theorem Term.nullable_of_at {d : Nat} {t : Term T N A} {a : A}
    (h : (t.at d).Nullable (fun r => ν r.2) a) : t.Nullable ν a := by
  induction t with
  | bind p k ihp ihk => obtain ⟨b, hp, hk⟩ := h; exact ⟨b, ihp hp, ihk b hk⟩
  | orElse p q ihp ihq => exact h.imp ihp ihq
  | quiet p ih => exact ih h
  | label l p ih => exact ih h
  | _ => exact h

/-- The calls in a term of level `d` go to rules of level `d`. -/
theorem Term.leftCalls_of_at {d : Nat} {t : Term T N A} {r : Σ B, Leveled N B}
    (h : (t.at d).LeftCalls (fun r => ν r.2) r) : r.2.1 = d ∧ t.LeftCalls ν ⟨r.1, r.2.2⟩ := by
  induction t with
  | bind p k ihp ihk =>
    rcases h with h | ⟨a, hp, h⟩
    · exact (ihp h).imp id .inl
    · exact (ihk a h).imp id fun h => .inr ⟨a, nullable_of_at hp, h⟩
  | orElse p q ihp ihq =>
    rcases h with h | h
    · exact (ihp h).imp id .inl
    · exact (ihq h).imp id .inr
  | quiet p ih => exact ih h
  | label l p ih => exact ih h
  | rule r' => obtain rfl := h; exact ⟨rfl, rfl⟩
  | _ => exact h.elim

/-- **Termination with a limit.** Every term returns on every input, if the chains of calls without
consuming input end for the rules that are not counted. This is sufficient, but not necessary. -/
theorem limit_returns (hν : g.CoversNullable ν)
    (hl : WellFounded fun r' r : Σ A, N A => ¬ counted _ r.2 ∧ (g _ r.2).LeftCalls ν r')
    (t : Term T (Leveled N) A) (w : Array T) {i : Nat} (hi : i ≤ w.size) :
    ∃ x, Returns (g.limit counted l) t w i x := by
  refine Grammar.NoLeftRecursion.returns (ν := fun r => ν r.2) (fun {A} r a h => ?_)
    ?_ t w hi
  · obtain ⟨d, r⟩ := r
    refine hν r a ?_
    simp only [Grammar.limit] at h
    split at h
    · split at h
      · exact (h.elim id id).elim
      · exact Term.nullable_of_at h
    · exact Term.nullable_of_at h
  · refine ⟨fun (⟨A, d, r⟩ : Σ A, Leveled N A) => ?_⟩
    -- By induction on the level, and then on the calls of the rules that are not counted.
    induction d using Nat.strongRecOn generalizing A r with
    | ind d ihd =>
      generalize hc : (⟨A, r⟩ : Σ A, N A) = c
      induction c using hl.induction generalizing A r with
      | _ c ihc =>
        subst hc
        refine ⟨_, fun ⟨B, d', r'⟩ h => ?_⟩
        simp only [Grammar.limit] at h
        split at h
        · split at h
          · exact (h.elim id id).elim
          · obtain ⟨rfl, -⟩ := Term.leftCalls_of_at h
            exact ihd _ (Nat.lt_succ_self _) B r'
        · next hr =>
          obtain ⟨rfl, h'⟩ := Term.leftCalls_of_at h
          exact ihc ⟨B, r'⟩ ⟨hr, h'⟩ B r' rfl

/-- If every rule is counted, no condition is left. -/
theorem limit_returns_of_counted (h : ∀ A (r : N A), counted A r) (t : Term T (Leveled N) A)
    (w : Array T) {i : Nat} (hi : i ≤ w.size) : ∃ x, Returns (g.limit counted l) t w i x :=
  limit_returns (ν := fun _ _ => True) (fun _ _ _ => trivial)
    ⟨fun _ => ⟨_, fun _ hr => (hr.1 (h ..)).elim⟩⟩ t w hi

end Termination

/-! ## Examples -/

section Examples

private inductive DepthRule : Type → Type
  | depth : DepthRule Nat
  | loop : DepthRule Nat

private def char (c : Char) : Term Char N Char := .satisfy c.toString (· == c)

/-- `depth` counts the parentheses around nothing, as in "(())", and `loop` is `loop = loop`. -/
private def depthGrammar : Grammar Char DepthRule
  | _, .depth =>
    .orElse
      (.bind (char '(') fun _ => .bind (.rule .depth) fun n => .bind (char ')') fun _ =>
        .pure (n + 1))
      (.pure 0)
  | _, .loop => .rule .loop

private def limited : Grammar Char (Leveled DepthRule) :=
  depthGrammar.limit (fun _ _ => true) "at most 1 levels of nesting"

-- "()" has one level of nesting, and "(())" has two.
#guard match run limited 9 (.recursiveUpTo 1 .depth) #['(', ')'] 0 with
  | some (_, .success 1 2) => true
  | _ => false
#guard match run limited 9 (.recursiveUpTo 1 .depth) #['(', '(', ')', ')'] 0 with
  | some (some (2, x), .committed) => x.toList == ["at most 1 levels of nesting"]
  | _ => false

/-- The assumption of `Returns.of_limit` is necessary: on "(", the limit 0 commits,
but without the limit, the parser goes back and returns 0. -/
example :
    (∃ log, Returns limited (.recursiveUpTo 0 .depth) #['('] 0 (log, .committed)) ∧
      ∃ log, Returns depthGrammar (.rule .depth) #['('] 0 (log, .success 0 0) :=
  ⟨⟨_, 2, rfl⟩, ⟨_, 2, rfl⟩⟩

/-- If the limit commits, the parser without the limit may also diverge. -/
example (w : Array Char) (i : Nat) :
    (∃ log, Returns limited (.recursiveUpTo 0 .loop) w i (log, .committed)) ∧
      ∀ x, ¬ Returns depthGrammar (.rule .loop) w i x := by
  refine ⟨⟨_, 2, rfl⟩, fun x ⟨n, h⟩ => ?_⟩
  induction n with
  | zero => simp [run, runWith, runRules] at h
  | succ n ih => exact ih h

/-- The limit does not help with rules that are not counted: if `loop` is not, it still diverges. -/
example (d : Nat) (w : Array Char) (i : Nat) (x) :
    ¬ Returns (depthGrammar.limit (fun _ _ => false) l) (.rule (d, .loop)) w i x :=
  have h : Calls (depthGrammar.limit (fun _ _ => false) l) w (.rule (d, .loop)) i
    ⟨Nat, d, .loop⟩ i := .rule
  (diverges_iff_chain (g := depthGrammar.limit (fun _ _ => false) l) (w := w)).mpr
    ⟨fun _ => (⟨Nat, d, .loop⟩, i), h, fun _ => h⟩ x

end Examples

end Sectio
