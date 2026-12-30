import Sectio.Soundness

/-!
# Laws

Equations between terms. Two terms are equal (`p ≃ q`) if they have the same meaning as parsers,
whatever the rule names mean: the same outcomes, the same logs, and the same divergence.
So the two sides can replace each other anywhere in a term (`Equiv.bind` and so on)
and in the rules of a grammar (`Equiv.returns_iff`).

Except for the laws about `label`, the proofs use only that `Log.join` is associative,
commutative and idempotent, with `none` as its identity. They never look inside a log.
-/

namespace Sectio

/-! ## Logs form a join-semilattice -/

namespace Log

@[simp] theorem none_join (x : Log) : join none x = x := by cases x <;> rfl

@[simp] theorem join_none (x : Log) : join x none = x := by cases x <;> rfl

@[simp] theorem join_self (x : Log) : join x x = x := by
  rcases x with _ | ⟨k, x⟩
  · rfl
  · have h : x ∪ x = x := Std.ExtTreeSet.ext_mem fun a => by simp
    simp [join, h]

theorem join_comm (x y : Log) : join x y = join y x := by
  rcases x with _ | ⟨k, x⟩ <;> rcases y with _ | ⟨l, y⟩ <;> try rfl
  have h : x ∪ y = y ∪ x := Std.ExtTreeSet.ext_mem fun a => by simp [or_comm]
  rcases Nat.lt_trichotomy k l with hkl | rfl | hkl
  · simp [join, hkl, Nat.lt_asymm hkl]
  · simp [join, h]
  · simp [join, hkl, Nat.lt_asymm hkl]

theorem join_assoc (x y z : Log) : join (join x y) z = join x (join y z) := by
  rcases x with _ | ⟨k, x⟩ <;> rcases y with _ | ⟨l, y⟩ <;> rcases z with _ | ⟨m, z⟩ <;>
    try simp
  have h : x ∪ y ∪ z = x ∪ (y ∪ z) := Std.ExtTreeSet.ext_mem fun a => by simp [or_assoc]
  grind [join]

theorem join_left_comm (x y z : Log) : join x (join y z) = join y (join x z) := by
  rw [← join_assoc, join_comm x y, join_assoc]

@[simp] theorem join_self_left (x y : Log) : join x (join x y) = join x y := by
  rw [← join_assoc, join_self]

end Log

/-! ## Equality of terms -/

variable {T : Type} {N : Type → Type} {A B C : Type}

/-- `p` and `q` have the same meaning as parsers, whatever parsers `ρ` the rule names stand for. -/
def Equiv (p q : Term T N A) : Prop :=
  ∀ ρ : ∀ A, N A → Parser T A, runWith ρ p = runWith ρ q

@[inherit_doc] scoped infix:50 " ≃ " => Equiv

namespace Equiv

theorem refl (p : Term T N A) : p ≃ p := fun _ => rfl

theorem symm {p q : Term T N A} (h : p ≃ q) : q ≃ p := fun ρ => (h ρ).symm

theorem trans {p q r : Term T N A} (h₁ : p ≃ q) (h₂ : q ≃ r) : p ≃ r :=
  fun ρ => (h₁ ρ).trans (h₂ ρ)

/-- To prove an equation, compare the results at every input and position. -/
theorem of_run {p q : Term T N A}
    (h : ∀ (ρ : ∀ A, N A → Parser T A) w i, runWith ρ p w i = runWith ρ q w i) : p ≃ q :=
  fun ρ => funext fun w => funext fun i => h ρ w i

/-! Equal terms can be exchanged inside every form of terms. -/

theorem bind {p p' : Term T N A} {k k' : A → Term T N B} (hp : p ≃ p') (hk : ∀ a, k a ≃ k' a) :
    .bind p k ≃ .bind p' k' := fun ρ => by
  have hk : (fun a => runWith ρ (k a)) = fun a => runWith ρ (k' a) := funext fun a => hk a ρ
  funext w i
  simp only [runWith, hp ρ, fun a => congrFun hk a]

theorem orElse {p p' q q' : Term T N A} (hp : p ≃ p') (hq : q ≃ q') :
    .orElse p q ≃ .orElse p' q' := fun ρ => by
  funext w i
  simp only [runWith, hp ρ, hq ρ]

theorem quiet {p q : Term T N A} (h : p ≃ q) : .quiet p ≃ .quiet q := fun ρ => by
  funext w i
  simp only [runWith, h ρ]

theorem label (l : Label) {p q : Term T N A} (h : p ≃ q) : .label l p ≃ .label l q := fun ρ => by
  funext w i
  simp only [runWith, h ρ]

/-- Exchanging equal terms, also in every rule of the grammar, does not change what is returned.
In particular, it does not change divergence. -/
theorem returns_iff {g g' : Grammar T N} (hg : ∀ A (r : N A), g A r ≃ g' A r)
    {p q : Term T N A} (h : p ≃ q) (w : Array T) (i : Nat) (x : Log × Outcome A) :
    Returns g p w i x ↔ Returns g' q w i x := by
  have hr (n : Nat) : runRules g n = runRules g' n := by
    induction n with
    | zero => rfl
    | succ n ih => funext A r; simp only [runRules, ih, hg A r _]
  simp only [Returns, run, hr, h _]

end Equiv

/-- Compares both sides after running `p`, and then after running what follows it. -/
local macro "cases_run " t:term : tactic =>
  `(tactic| rcases $t:term with _ | ⟨_, _ | _ | _⟩)

namespace Laws

open Term

/-! ## Sequencing is a monad -/

theorem pure_bind (a : A) (k : A → Term T N B) : .bind (.pure a) k ≃ k a := .of_run fun ρ w i => by
  simp [runWith]

theorem bind_pure (p : Term T N A) : .bind p .pure ≃ p := .of_run fun ρ w i => by
  simp only [runWith]
  cases_run runWith ρ p w i <;> simp

theorem bind_assoc (p : Term T N A) (k : A → Term T N B) (h : B → Term T N C) :
    .bind (.bind p k) h ≃ .bind p fun a => .bind (k a) h := .of_run fun ρ w i => by
  simp only [runWith]
  rcases runWith ρ p w i with _ | ⟨_, ⟨a, j⟩ | _ | _⟩ <;> simp
  rcases runWith ρ (k a) w j with _ | ⟨_, ⟨b, m⟩ | _ | _⟩ <;> simp
  cases_run runWith ρ (h b) w m <;> simp [Log.join_assoc]

/-! ## Choice -/

theorem orElse_assoc (p q r : Term T N A) :
    .orElse (.orElse p q) r ≃ .orElse p (.orElse q r) := .of_run fun ρ w i => by
  simp only [runWith]
  cases_run runWith ρ p w i <;> simp
  cases_run runWith ρ q w i <;> simp
  cases_run runWith ρ r w i <;> simp [Log.join_assoc]

theorem empty_orElse (p : Term T N A) : .orElse .empty p ≃ p := .of_run fun ρ w i => by
  simp only [runWith]
  cases_run runWith ρ p w i <;> simp

theorem orElse_empty (p : Term T N A) : .orElse p .empty ≃ p := .of_run fun ρ w i => by
  simp only [runWith]
  cases_run runWith ρ p w i <;> simp

theorem orElse_self (p : Term T N A) : .orElse p p ≃ p := .of_run fun ρ w i => by
  simp only [runWith]
  cases_run runWith ρ p w i <;> simp

theorem pure_orElse (a : A) (p : Term T N A) : .orElse (.pure a) p ≃ .pure a :=
  .of_run fun _ _ _ => rfl

/-- **Left factoring.** The right side may run `p` twice, and the left side runs it once.
The log of the second run disappears because `Log.join` is commutative and idempotent. -/
theorem bind_orElse (p : Term T N A) (k h : A → Term T N B) :
    (.bind p fun a => .orElse (k a) (h a)) ≃ .orElse (.bind p k) (.bind p h) :=
  .of_run fun ρ w i => by
    simp only [runWith]
    rcases runWith ρ p w i with _ | ⟨_, ⟨a, j⟩ | _ | _⟩ <;> simp
    cases_run runWith ρ (k a) w j <;> simp
    cases_run runWith ρ (h a) w j <;> simp [Log.join_assoc, Log.join_left_comm]

/-! ## `must` -/

theorem must_must (p : Term T N A) : must (must p) ≃ must p := .of_run fun ρ w i => by
  simp only [must, runWith]
  cases_run runWith ρ p w i <;> simp

theorem must_orElse_left (p q : Term T N A) : .orElse (must p) q ≃ must p := .of_run fun ρ w i => by
  simp only [must, runWith]
  cases_run runWith ρ p w i <;> simp

theorem must_orElse (p q : Term T N A) : must (.orElse p q) ≃ .orElse p (must q) :=
  orElse_assoc p q .abort

theorem must_bind (p : Term T N A) (k : A → Term T N B) :
    must (.bind p k) ≃ .bind (must p) fun a => must (k a) := .of_run fun ρ w i => by
  simp only [must, runWith]
  rcases runWith ρ p w i with _ | ⟨_, ⟨a, j⟩ | _ | _⟩ <;> simp
  cases_run runWith ρ (k a) w j <;> simp

/-- **Right distributivity**, which holds only because `must` keeps `k` from failing recoverably.
See `not_orElse_bind`. -/
theorem orElse_bind_must (p q : Term T N A) (k : A → Term T N B) :
    (.bind (.orElse p q) fun a => must (k a)) ≃
      .orElse (.bind p fun a => must (k a)) (.bind q fun a => must (k a)) :=
  .of_run fun ρ w i => by
    simp only [must, runWith]
    rcases runWith ρ p w i with _ | ⟨_, ⟨a, j⟩ | _ | _⟩ <;> simp
    · cases_run runWith ρ (k a) w j <;> simp
    · rcases runWith ρ q w i with _ | ⟨_, ⟨a, j⟩ | _ | _⟩ <;> simp
      cases_run runWith ρ (k a) w j <;> simp [Log.join_assoc]

/-! ## `quiet` -/

theorem quiet_orElse (p q : Term T N A) :
    .quiet (.orElse p q) ≃ .orElse (.quiet p) (.quiet q) := .of_run fun ρ w i => by
  simp only [runWith]
  cases_run runWith ρ p w i <;> simp
  cases_run runWith ρ q w i <;> simp

theorem quiet_bind (p : Term T N A) (k : A → Term T N B) :
    .quiet (.bind p k) ≃ .bind (.quiet p) fun a => .quiet (k a) := .of_run fun ρ w i => by
  simp only [runWith]
  rcases runWith ρ p w i with _ | ⟨_, ⟨a, j⟩ | _ | _⟩ <;> simp
  cases_run runWith ρ (k a) w j <;> simp

theorem quiet_quiet (p : Term T N A) : .quiet (.quiet p) ≃ .quiet p := .of_run fun ρ w i => by
  simp only [runWith]
  cases_run runWith ρ p w i <;> simp

/-! ## `label` -/

/-- What `label l` does to a log at the start position `i`. -/
def relabel (l : Label) (i : Nat) : Log → Log
  | some (k, x) => some (k, if k = i then {l} else x)
  | none => none

theorem runWith_label (ρ : ∀ A, N A → Parser T A) (l : Label) (p : Term T N A)
    (w : Array T) (i : Nat) :
    runWith ρ (.label l p) w i = (runWith ρ p w i).map fun (log, r) => (relabel l i log, r) := by
  simp only [runWith]
  rcases runWith ρ p w i with _ | ⟨_ | _, _⟩ <;> rfl

theorem runWith_orElse (ρ : ∀ A, N A → Parser T A) (p q : Term T N A) (w : Array T) (i : Nat) :
    runWith ρ (.orElse p q) w i =
      match runWith ρ p w i with
      | some (log, .recoverable) =>
        (runWith ρ q w i).map fun (log', r) => (log.join log', r)
      | other => other := rfl

theorem relabel_join (l : Label) (i : Nat) (x y : Log) :
    relabel l i (x.join y) = (relabel l i x).join (relabel l i y) := by
  rcases x with _ | ⟨k, x⟩ <;> rcases y with _ | ⟨m, y⟩ <;>
    try (simp [relabel]; done)
  have h : ({l} ∪ {l} : Labels) = {l} := Std.ExtTreeSet.ext_mem fun a => by simp
  grind [relabel, Log.join]

theorem relabel_relabel (l m : Label) (i : Nat) (x : Log) :
    relabel l i (relabel m i x) = relabel l i x := by
  rcases x with _ | ⟨k, x⟩
  · rfl
  · by_cases hi : k = i <;> simp [relabel, hi]

theorem label_orElse (l : Label) (p q : Term T N A) :
    .label l (.orElse p q) ≃ .orElse (.label l p) (.label l q) := .of_run fun ρ w i => by
  simp only [runWith_label, runWith_orElse]
  cases_run runWith ρ p w i <;> simp
  cases_run runWith ρ q w i <;> simp [relabel_join]

theorem label_label (l m : Label) (p : Term T N A) : .label l (.label m p) ≃ .label l p :=
  .of_run fun ρ w i => by
    simp only [runWith_label]
    cases_run runWith ρ p w i <;> simp [relabel_relabel]

theorem label_expected (l m : Label) : .label l (.expected m) ≃ (.expected l : Term T N A) :=
  .of_run fun _ _ _ => by simp [runWith]

theorem label_empty (l : Label) : .label l .empty ≃ (.empty : Term T N A) :=
  .of_run fun _ _ _ => rfl

theorem label_abort (l : Label) : .label l .abort ≃ (.abort : Term T N A) :=
  .of_run fun _ _ _ => rfl

theorem label_must (l : Label) (p : Term T N A) : .label l (must p) ≃ must (.label l p) :=
  (label_orElse l p .abort).trans (.orElse (.refl _) (label_abort l))

theorem quiet_label (l : Label) (p : Term T N A) : .quiet (.label l p) ≃ .quiet p :=
  .of_run fun ρ w i => by
    simp only [runWith]
    rcases runWith ρ p w i with _ | ⟨_ | _, _⟩ <;> rfl

theorem label_quiet (l : Label) (p : Term T N A) : .label l (.quiet p) ≃ .quiet p :=
  .of_run fun ρ w i => by
    simp only [runWith]
    cases_run runWith ρ p w i <;> simp

/-! ## `opaque` -/

theorem opaque_orElse (l : Label) (p q : Term T N A) :
    «opaque» l (.orElse p q) ≃ .orElse («opaque» l p) («opaque» l q) := .of_run fun ρ w i => by
  simp only [«opaque», runWith]
  cases_run runWith ρ p w i <;> simp
  cases_run runWith ρ q w i <;> simp

theorem opaque_must (l : Label) (p : Term T N A) :
    «opaque» l (must p) ≃ must («opaque» l p) := .of_run fun ρ w i => by
  simp only [«opaque», must, runWith]
  cases_run runWith ρ p w i <;> simp

/-! ## `count` -/

theorem count_congr (n : Nat) {p q : Term T N A} (h : p ≃ q) : count n p ≃ count n q := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .bind h fun _ => .bind ih fun _ => .refl _

theorem count_zero (p : Term T N A) : count 0 p ≃ .pure [] := .refl _

theorem count_one (p : Term T N A) : count 1 p ≃ .bind p fun x => .pure [x] :=
  .bind (.refl p) fun _ => pure_bind _ _

/-- The laws of sequencing are enough to split the repetitions into two groups. -/
theorem count_add (m n : Nat) (p : Term T N A) :
    count (m + n) p ≃ .bind (count m p) fun xs => .bind (count n p) fun ys => .pure (xs ++ ys) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact .symm ((pure_bind _ _).trans (bind_pure _))
  | succ m ih =>
    rw [Nat.succ_add]
    refine .trans (.bind (.refl p) fun x => ?_) (.symm (bind_assoc _ _ _))
    refine .trans (.bind ih fun _ => .refl _) (.trans (bind_assoc _ _ _) (.symm ?_))
    refine .trans (bind_assoc _ _ _) (.bind (.refl _) fun xs => ?_)
    refine .trans (pure_bind _ _) (.symm ?_)
    exact .trans (bind_assoc _ _ _) (.bind (.refl _) fun ys => pure_bind _ _)

theorem must_count (n : Nat) (p : Term T N A) : must (count n p) ≃ count n (must p) := by
  induction n with
  | zero => exact pure_orElse _ _
  | succ n ih =>
    refine .trans (must_bind _ _) (.bind (.refl _) fun x => ?_)
    exact .trans (must_bind _ _) (.bind ih fun _ => pure_orElse _ _)

theorem quiet_count (n : Nat) (p : Term T N A) : .quiet (count n p) ≃ count n (.quiet p) := by
  have quiet_pure {B : Type} (b : B) : .quiet (.pure b) ≃ (.pure b : Term T N B) :=
    .of_run fun _ _ _ => rfl
  induction n with
  | zero => exact quiet_pure _
  | succ n ih =>
    refine .trans (quiet_bind _ _) (.bind (.refl _) fun x => ?_)
    exact .trans (quiet_bind _ _) (.bind ih fun _ => quiet_pure _)

/-! ## Equations that fail -/

/-- Choice is not commutative: the left side wins. -/
theorem not_orElse_comm :
    ¬ ∀ p q : Term Char NoRule Nat, .orElse p q ≃ .orElse q p := fun h => by
  have := congrFun (congrFun (h (.pure 0) (.pure 1) fun _ r => nomatch r) #[]) 0
  simp [runWith] at this

/-- `empty` does not absorb from the right: `p` may have committed. -/
theorem not_bind_empty :
    ¬ ∀ p : Term Char NoRule Nat, (.bind p fun _ => .empty) ≃ (.empty : Term Char NoRule Nat) :=
  fun h => by
    have := congrFun (congrFun (h .abort fun _ r => nomatch r) #[]) 0
    simp [runWith] at this

/-- Right distributivity fails without `must`: once `p` has succeeded, `q` is not tried. -/
theorem not_orElse_bind :
    ¬ ∀ (p q : Term Char NoRule Nat) (k : Nat → Term Char NoRule Nat),
      .bind (.orElse p q) k ≃ .orElse (.bind p k) (.bind q k) := fun h => by
  have := congrFun (congrFun
    (h (.pure 0) (.pure 1) (fun | 0 => .empty | n => .pure n) fun _ r => nomatch r) #[]) 0
  simp [runWith] at this

end Laws

end Sectio
