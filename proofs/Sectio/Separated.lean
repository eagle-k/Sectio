import Sectio.Termination

/-!
# Termination of separated repetitions

`sepBy1`, `sepBy`, `chainl1` and `chainr1` read one `p`, and then repeat a separator and a `p`.
They terminate if neither `p` nor the separator diverges,
and the two together never succeed without consuming input.
Each of them alone may do so. As for `many`, this is sufficient, but not necessary.

These theorems assume that `p` returns, so they cannot be used for a `p` that contains the same
repetition again, such as a list of lists. `Grammar.NoLeftRecursion.returns` covers that case
(see `Sectio.NestedTermination`).
-/

namespace Sectio

variable {T : Type} {N : Type → Type} {A B C D : Type}

/-! ## Derived terms

The repetition needs a rule name. To use these terms in a grammar, add a rule name `r`, assign
`manyBody (keepRight sep p) (.rule r)` (for `sepBy1` and `sepBy`) or
`manyBody (operation p op) (.rule r)` (for `chainl1` and `chainr1`) to it, and pass `.rule r`. -/

namespace Term

def map2 (f : A → B → C) (p : Term T N A) (q : Term T N B) : Term T N C :=
  .bind p fun a => .bind q fun b => .pure (f a b)

def keepRight (p : Term T N A) (q : Term T N B) : Term T N B := map2 (fun _ b => b) p q

/-- `sepBy1 p sep`, given the term for `many (keepRight sep p)`. -/
def sepBy1 (p : Term T N A) (many : Term T N (List A)) : Term T N (List A) :=
  map2 (fun x xs => x :: xs) p many

/-- `sepBy p sep`, given the term for `many (keepRight sep p)`. -/
def sepBy (p : Term T N A) (many : Term T N (List A)) : Term T N (List A) :=
  .orElse (sepBy1 p many) (.pure [])

/-- An operator and the operand after it. -/
def operation (p : Term T N A) (op : Term T N (A → A → A)) : Term T N ((A → A → A) × A) :=
  map2 (fun f y => (f, y)) op p

def combineLeft (first : A) (rest : List ((A → A → A) × A)) : A :=
  rest.foldl (fun x (f, y) => f x y) first

def combineRight (first : A) : List ((A → A → A) × A) → A
  | [] => first
  | (f, y) :: rest => f first (combineRight y rest)

/-- `chainl1 p op`, given the term for `many (operation p op)`. -/
def chainl1 (p : Term T N A) (many : Term T N (List ((A → A → A) × A))) : Term T N A :=
  map2 combineLeft p many

/-- `chainr1 p op`, given the term for `many (operation p op)`. -/
def chainr1 (p : Term T N A) (many : Term T N (List ((A → A → A) × A))) : Term T N A :=
  map2 combineRight p many

end Term

open Term

/-! ## Results of sequences and choices -/

/-- A sequence returns if its first part does, and so does what follows each success of it. -/
theorem Returns.exists_bind {g : Grammar T N} {p : Term T N A} {k : A → Term T N B}
    {w : Array T} {i : Nat} (hp : ∃ x, Returns g p w i x)
    (hk : ∀ log a j, Returns g p w i (log, .success a j) → ∃ x, Returns g (k a) w j x) :
    ∃ x, Returns g (.bind p k) w i x := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  simp only [← hρ] at hp hk ⊢
  obtain ⟨⟨log, ⟨a, j⟩ | _ | _⟩, hp⟩ := hp
  · obtain ⟨x, hx⟩ := hk _ _ _ hp
    simp [runWith, hp, hx]
  · simp [runWith, hp]
  · simp [runWith, hp]

/-- A choice returns if both of its sides do. -/
theorem Returns.exists_orElse {g : Grammar T N} {p q : Term T N A} {w : Array T} {i : Nat}
    (hp : ∃ x, Returns g p w i x) (hq : ∃ x, Returns g q w i x) :
    ∃ x, Returns g (.orElse p q) w i x := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  simp only [← hρ] at hp hq ⊢
  obtain ⟨⟨log, ⟨a, j⟩ | _ | _⟩, hp⟩ := hp <;> obtain ⟨x, hq⟩ := hq <;> simp [runWith, hp, hq]

/-- A choice returns only if its left side does. -/
theorem Returns.of_orElse {g : Grammar T N} {p q : Term T N A} {w : Array T} {i : Nat}
    {x : Log × Outcome A} (h : Returns g (.orElse p q) w i x) : ∃ y, Returns g p w i y := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  simp only [← hρ] at h ⊢
  cases hp : runWith ρ p w i with
  | none => simp [runWith, hp] at h
  | some y => exact ⟨y, rfl⟩

/-- If a sequence returns after a success of its first part, then so does what follows. -/
theorem Returns.of_bind {g : Grammar T N} {p : Term T N A} {k : A → Term T N B}
    {w : Array T} {i j : Nat} {log : Log} {a : A} {x : Log × Outcome B}
    (hp : Returns g p w i (log, .success a j)) (h : Returns g (.bind p k) w i x) :
    ∃ y, Returns g (k a) w j y := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  simp only [← hρ] at hp h ⊢
  cases hk : runWith ρ (k a) w j with
  | none => simp [runWith, hp, hk] at h
  | some y => exact ⟨y, rfl⟩

theorem Returns.exists_map2 {g : Grammar T N} (f : A → B → C) {p : Term T N A} {q : Term T N B}
    {w : Array T} {i : Nat} (hp : ∃ x, Returns g p w i x)
    (hq : ∀ log a j, Returns g p w i (log, .success a j) → ∃ x, Returns g q w j x) :
    ∃ x, Returns g (map2 f p q) w i x :=
  Returns.exists_bind hp fun log a j h =>
    Returns.exists_bind (hq log a j h) fun _ _ _ _ => ⟨_, 0, rfl⟩

/-- Both parts of a successful `map2` succeed, one after the other. -/
theorem Returns.of_map2_success {g : Grammar T N} {f : A → B → C} {p : Term T N A}
    {q : Term T N B} {w : Array T} {i j : Nat} {log : Log} {c : C}
    (h : Returns g (map2 f p q) w i (log, .success c j)) :
    ∃ log₁ a m log₂ b, Returns g p w i (log₁, .success a m) ∧
      Returns g q w m (log₂, .success b j) := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  simp only [← hρ] at h ⊢
  rcases hp : runWith ρ p w i with _ | ⟨log₁, ⟨a, m⟩ | _ | _⟩ <;>
    simp only [map2, runWith, hp] at h <;> try simp at h
  rcases hq : runWith ρ q w m with _ | ⟨log₂, ⟨b, m'⟩ | _ | _⟩ <;> simp [hq] at h
  obtain ⟨_, ⟨-, -, rfl⟩, -⟩ := h
  exact ⟨log₁, a, m, log₂, b, rfl, hq⟩

theorem Returns.map2_success {g : Grammar T N} (f : A → B → C) {p : Term T N A} {q : Term T N B}
    {w : Array T} {i j m : Nat} {log₁ log₂ : Log} {a : A} {b : B}
    (hp : Returns g p w i (log₁, .success a m)) (hq : Returns g q w m (log₂, .success b j)) :
    Returns g (map2 f p q) w i (log₁.join log₂, .success (f a b) j) := by
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  simp only [← hρ] at hp hq ⊢
  cases log₂ <;> simp [map2, runWith, hp, hq, Log.join]

/-! ## Termination -/

/-- A sufficient condition for repeating `sep` and `p` from `i` on:
both return at every position, and they do not both succeed there without consuming input.
It is not necessary, because it also restricts positions that the repetition never reaches. -/
structure Repeatable (g : Grammar T N) (sep : Term T N B) (p : Term T N A)
    (w : Array T) (i : Nat) : Prop where
  sep_returns : ∀ k, i ≤ k → k ≤ w.size → ∃ x, Returns g sep w k x
  returns : ∀ k, i ≤ k → k ≤ w.size → ∃ x, Returns g p w k x
  consumes : ∀ k, i ≤ k → k ≤ w.size → ∀ log₁ b log₂ a,
    Returns g sep w k (log₁, .success b k) → ¬ Returns g p w k (log₂, .success a k)

/-- One `p` and then the repetition of `sep` and `p` returns, however the results are combined. -/
theorem separated_terminates {g : Grammar T N} {sep : Term T N B} {p : Term T N A}
    {f : A → List C → D} {h : B → A → C} {r : N (List C)}
    (hr : g _ r = .manyBody (map2 h sep p) (.rule r)) {w : Array T} {i : Nat} (hi : i ≤ w.size)
    (hp : Repeatable g sep p w i) : ∃ x, Returns g (map2 f p (.rule r)) w i x := by
  refine Returns.exists_map2 f (hp.returns i (Nat.le_refl i) hi) fun log a j hj => ?_
  have ⟨hij, hj⟩ := hj.bounds hi
  refine many_terminates hr hj fun k hjk hk => ?_
  have hik := Nat.le_trans hij hjk
  obtain ⟨⟨log, o⟩, ho⟩ := Returns.exists_map2 h (hp.sep_returns k hik hk) fun _ _ m hm =>
    have ⟨hkm, hm⟩ := hm.bounds hk
    hp.returns m (Nat.le_trans hik hkm) hm
  refine ⟨log, o, ho, ?_⟩
  rintro c rfl
  -- If both together stop where they started, then so does each of them.
  obtain ⟨log₁, b, m, log₂, a, hs, ha⟩ := ho.of_map2_success
  have ⟨hkm, hm⟩ := hs.bounds hk
  obtain rfl : k = m := Nat.le_antisymm hkm (ha.bounds hm).1
  exact hp.consumes k hik hk _ _ _ _ hs ha

/-- **Termination of `sepBy1`.** -/
theorem sepBy1_terminates {g : Grammar T N} {p : Term T N A} {sep : Term T N B} {r : N (List A)}
    (hr : g _ r = .manyBody (keepRight sep p) (.rule r)) {w : Array T} {i : Nat}
    (hi : i ≤ w.size) (hp : Repeatable g sep p w i) :
    ∃ x, Returns g (sepBy1 p (.rule r)) w i x :=
  separated_terminates hr hi hp

/-- **Termination of `sepBy`.** -/
theorem sepBy_terminates {g : Grammar T N} {p : Term T N A} {sep : Term T N B} {r : N (List A)}
    (hr : g _ r = .manyBody (keepRight sep p) (.rule r)) {w : Array T} {i : Nat}
    (hi : i ≤ w.size) (hp : Repeatable g sep p w i) :
    ∃ x, Returns g (sepBy p (.rule r)) w i x :=
  Returns.exists_orElse (sepBy1_terminates hr hi hp) ⟨_, 0, rfl⟩

/-- **Termination of `chainl1`.** -/
theorem chainl1_terminates {g : Grammar T N} {p : Term T N A} {op : Term T N (A → A → A)}
    {r : N (List ((A → A → A) × A))} (hr : g _ r = .manyBody (operation p op) (.rule r))
    {w : Array T} {i : Nat} (hi : i ≤ w.size) (hp : Repeatable g op p w i) :
    ∃ x, Returns g (chainl1 p (.rule r)) w i x :=
  separated_terminates hr hi hp

/-- **Termination of `chainr1`.** -/
theorem chainr1_terminates {g : Grammar T N} {p : Term T N A} {op : Term T N (A → A → A)}
    {r : N (List ((A → A → A) × A))} (hr : g _ r = .manyBody (operation p op) (.rule r))
    {w : Array T} {i : Nat} (hi : i ≤ w.size) (hp : Repeatable g op p w i) :
    ∃ x, Returns g (chainr1 p (.rule r)) w i x :=
  separated_terminates hr hi hp

/-! ## Divergence

If `sep` and `p` both succeed without consuming input right after the first `p`,
the repetition diverges. So `Repeatable.consumes` cannot simply be dropped.
This is not the converse of termination: `Repeatable` may fail at a position that is never reached,
and then the repetition may still return (see the examples). -/

theorem separated_diverges {g : Grammar T N} {sep : Term T N B} {p : Term T N A}
    {f : A → List C → D} {h : B → A → C} {r : N (List C)}
    (hr : g _ r = .manyBody (map2 h sep p) (.rule r)) {w : Array T} {i j : Nat}
    {log log₁ log₂ : Log} {a a' : A} {b : B} (hp : Returns g p w i (log, .success a j))
    (hs : Returns g sep w j (log₁, .success b j)) (hp' : Returns g p w j (log₂, .success a' j))
    (x) : ¬ Returns g (map2 f p (.rule r)) w i x := by
  intro hx
  obtain ⟨y, hy⟩ := Returns.of_bind hp hx
  obtain ⟨ρ, -, hρ⟩ := Returns.exists_solution g
  have hn : runWith ρ (.rule r) w j = none := Option.eq_none_iff_forall_ne_some.mpr fun z hz =>
    many_diverges hr (.map2_success h hs hp') z ((hρ ..).mp hz)
  have hy := (hρ ..).mpr hy
  simp [runWith] at hn hy
  simp [hn] at hy

theorem sepBy1_diverges {g : Grammar T N} {p : Term T N A} {sep : Term T N B} {r : N (List A)}
    (hr : g _ r = .manyBody (keepRight sep p) (.rule r)) {w : Array T} {i j : Nat}
    {log log₁ log₂ : Log} {a a' : A} {b : B} (hp : Returns g p w i (log, .success a j))
    (hs : Returns g sep w j (log₁, .success b j)) (hp' : Returns g p w j (log₂, .success a' j))
    (x) : ¬ Returns g (sepBy1 p (.rule r)) w i x :=
  separated_diverges hr hp hs hp' x

theorem sepBy_diverges {g : Grammar T N} {p : Term T N A} {sep : Term T N B} {r : N (List A)}
    (hr : g _ r = .manyBody (keepRight sep p) (.rule r)) {w : Array T} {i j : Nat}
    {log log₁ log₂ : Log} {a a' : A} {b : B} (hp : Returns g p w i (log, .success a j))
    (hs : Returns g sep w j (log₁, .success b j)) (hp' : Returns g p w j (log₂, .success a' j))
    (x) : ¬ Returns g (sepBy p (.rule r)) w i x := fun h =>
  let ⟨y, hy⟩ := h.of_orElse
  sepBy1_diverges hr hp hs hp' y hy

theorem chainl1_diverges {g : Grammar T N} {p : Term T N A} {op : Term T N (A → A → A)}
    {r : N (List ((A → A → A) × A))} (hr : g _ r = .manyBody (operation p op) (.rule r))
    {w : Array T} {i j : Nat} {log log₁ log₂ : Log} {a a' : A} {b : A → A → A}
    (hp : Returns g p w i (log, .success a j))
    (hs : Returns g op w j (log₁, .success b j)) (hp' : Returns g p w j (log₂, .success a' j))
    (x) : ¬ Returns g (chainl1 p (.rule r)) w i x :=
  separated_diverges hr hp hs hp' x

theorem chainr1_diverges {g : Grammar T N} {p : Term T N A} {op : Term T N (A → A → A)}
    {r : N (List ((A → A → A) × A))} (hr : g _ r = .manyBody (operation p op) (.rule r))
    {w : Array T} {i j : Nat} {log log₁ log₂ : Log} {a a' : A} {b : A → A → A}
    (hp : Returns g p w i (log, .success a j))
    (hs : Returns g op w j (log₁, .success b j)) (hp' : Returns g p w j (log₂, .success a' j))
    (x) : ¬ Returns g (chainr1 p (.rule r)) w i x :=
  separated_diverges hr hp hs hp' x

/-! ## Examples -/

section Examples

private inductive Rule : Type → Type
  | items : Rule (List Char)
  | operations : Rule (List ((Int → Int → Int) × Int))
  | units : Rule (List Unit)
  | unreached : Rule (List Char)

private def digit : Term Char Rule Char := .satisfy "digit" Char.isDigit
private def number : Term Char Rule Int := .bind digit fun c => .pure (c.toNat - '0'.toNat)
private def comma : Term Char Rule Char := .satisfy "," (· == ',')
private def minus : Term Char Rule (Int → Int → Int) :=
  .bind (.satisfy "-" (· == '-')) fun _ => .pure (· - ·)

private def grammar : Grammar Char Rule
  | _, .items => .manyBody (keepRight comma digit) (.rule .items)
  | _, .operations => .manyBody (operation number minus) (.rule .operations)
  | _, .units => .manyBody (.pure ()) (.rule .units)
  | _, .unreached => .manyBody (keepRight (.rule .units) digit) (.rule .unreached)

/-- The result and the next position, if `t` succeeds. -/
private def value {A : Type} (t : Term Char Rule A) (w : Array Char) : Option (A × Nat) :=
  match run grammar 9 t w 0 with
  | some (_, .success a j) => some (a, j)
  | _ => none

-- A separator without a `p` after it is not consumed.
#guard value (sepBy digit (.rule .items)) #['1', ',', '2', ','] == some (['1', '2'], 3)
#guard value (sepBy digit (.rule .items)) #['x'] == some ([], 0)
#guard value (sepBy1 digit (.rule .items)) #['x'] == none

-- `(7 - 2) - 1` and `7 - (2 - 1)`
#guard value (chainl1 number (.rule .operations)) #['7', '-', '2', '-', '1'] == some (4, 5)
#guard value (chainr1 number (.rule .operations)) #['7', '-', '2', '-', '1'] == some (6, 5)

/-- `satisfy` returns at every position, and a success of it consumes a token. -/
private theorem satisfy_returns (l : Label) (f : Char → Bool) (w : Array Char) (k : Nat) :
    ∃ log o, Returns grammar (.satisfy l f) w k (log, o) ∧ ∀ a, o ≠ .success a k := by
  cases hw : w[k]? with
  | none => exact ⟨_, .recoverable, ⟨0, by simp [run, runWith, Term.satisfy, hw]; rfl⟩, by simp⟩
  | some c =>
    cases hc : f c with
    | false =>
      exact ⟨_, .recoverable, ⟨0, by simp [run, runWith, Term.satisfy, hw, hc]; rfl⟩, by simp⟩
    | true =>
      exact ⟨_, .success c (k + 1),
        ⟨0, by simp [run, runWith, Term.satisfy, hw, hc]; rfl⟩, by simp⟩

/-- Reading digits separated by commas returns on every input,
because `comma` consumes a character. -/
example (w : Array Char) (i : Nat) (hi : i ≤ w.size) :
    ∃ x, Returns grammar (sepBy digit (.rule .items)) w i x := by
  refine sepBy_terminates rfl hi ⟨fun k _ _ => ?_, fun k _ _ => ?_, fun k _ _ _ _ _ _ h _ => ?_⟩
  · have ⟨_, _, h, _⟩ := satisfy_returns "," (· == ',') w k; exact ⟨_, h⟩
  · have ⟨_, _, h, _⟩ := satisfy_returns "digit" Char.isDigit w k; exact ⟨_, h⟩
  · have ⟨_, _, h', hne⟩ := satisfy_returns "," (· == ',') w k
    exact hne _ (Prod.mk.inj (h'.unique h)).2

/-- `Repeatable` is not necessary. The separator `many (pure ())` diverges everywhere,
but it never runs on "x", because the first `digit` already fails. -/
example : ¬ Repeatable grammar (.rule .units) digit #['x'] 0
    ∧ ∃ x, Returns grammar (sepBy digit (.rule .unreached)) #['x'] 0 x :=
  ⟨fun h =>
    let ⟨x, hx⟩ := h.sep_returns 0 (Nat.le_refl 0) (Nat.zero_le _)
    many_diverges rfl ⟨0, rfl⟩ x hx,
  ⟨_, 0, by
    simp [run, runWith, sepBy, sepBy1, map2, digit, Term.satisfy, show 'x'.isDigit = false by decide]
    rfl⟩⟩

end Examples

end Sectio
