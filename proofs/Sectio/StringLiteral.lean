import Sectio.LL1
import Sectio.Observation

/-!
# Example: string literals, read in chunks

A string literal can be parsed as `'"' (raw+ | escape)* '"'`, where `raw+` reads a run of ordinary
characters as one chunk. As a relation, this grammar is ambiguous: `raw+` may stop early, so there
are four ways to split "abc" into chunks. The parser finds only the longest runs. This does no harm,
because the decoded string is the same.

- On every input and from every position, the parser returns, and it is complete for whatever can
  be observed from the decoded string and the stop position (`string_preserves`). So the parser that
  decodes its result agrees with the relation (`decoded_iff`).
- It is not complete for the chunks (`chunks_not_complete`). `Lossless` and `OrderedLL1` fail, also
  if the result is decoded afterwards (`decoded_not_lossless`, `decoded_not_orderedLL1`).

`Preserves` is enough here. The more general `Retains` is not needed, because no choice has to make
up for a loss inside its left side.

The escapes are those of JSON, without `\uXXXX`.
-/

namespace Sectio

/-! ## The grammar -/

/-- A part of a string literal. -/
private inductive Chunk where
  | run (cs : List Char)
  | escape (c : Char)

/-- The characters that a chunk stands for. -/
private def Chunk.chars : Chunk → List Char
  | .run cs => cs
  | .escape 'b' => ['\x08']
  | .escape 'f' => ['\x0c']
  | .escape 'n' => ['\n']
  | .escape 'r' => ['\r']
  | .escape 't' => ['\t']
  | .escape c => [c]

private def decode (chunks : List Chunk) : List Char := chunks.flatMap Chunk.chars

/-- The characters that stand for themselves: all but quotes, backslashes and control characters. -/
private def isRaw (c : Char) : Bool := c != '"' && c != '\\' && 0x20 ≤ c.val

private def isEscape (c : Char) : Bool := "\"\\/bfnrt".toList.contains c

private inductive StringRule : Type → Type
  | raws : StringRule (List Char)
  | chunks : StringRule (List Chunk)

private def raw : AppTerm Char StringRule Char := .token "character" isRaw
private def char (c : Char) : AppTerm Char StringRule Char := .token c.toString (· == c)

/-- `raw+` -/
private def run1 : AppTerm Char StringRule Chunk :=
  .map2 (fun c cs => .run (c :: cs)) raw (.rule .raws)

private def escape : AppTerm Char StringRule Chunk :=
  .map2 (fun _ c => .escape c) (char '\\') (.token "escape" isEscape)

private def stringGrammar : AppGrammar Char StringRule
  | _, .raws => .manyBody raw (.rule .raws)
  | _, .chunks => .manyBody (.orElse run1 escape) (.rule .chunks)

/-- `'"' (raw+ | escape)* '"'` -/
private def string : AppTerm Char StringRule (List Chunk) :=
  .map2 (fun _ chunks => chunks) (char '"')
    (.map2 (fun chunks _ => chunks) (.rule .chunks) (char '"'))

/-- The same literal, with the decoded string as its result. -/
private def decoded : AppTerm Char StringRule (List Char) := .map decode string

/-! ## `map2` -/

section Map2

variable {T : Type} {N : Type → Type} {A B C R : Type} {g : AppGrammar T N} {w : Array T} {i : Nat}
  {f : A → B → C} {p : AppTerm T N A} {q : AppTerm T N B}

private theorem Spec.map2_iff {c : C} {j : Nat} :
    Spec g.toGrammar (AppTerm.map2 f p q).toTerm w i c j ↔
      ∃ a m b, Spec g.toGrammar p.toTerm w i a m ∧ Spec g.toGrammar q.toTerm w m b j ∧
        c = f a b := by
  simp only [AppTerm.toTerm, Spec.bind_iff, Spec.pure_iff]
  constructor
  · rintro ⟨a, m, hp, b, _, hq, rfl, rfl, -⟩
    exact ⟨a, m, b, hp, hq, rfl⟩
  · rintro ⟨a, m, b, hp, hq, rfl⟩
    exact ⟨a, m, hp, b, j, hq, rfl, rfl, hq.bounds.2⟩

private theorem Preserves.map2 {K : Observation C R} (hi : i ≤ w.size)
    (hp : Preserves g.toGrammar w p.toTerm i
      fun a m r => ∃ b j, Spec g.toGrammar q.toTerm w m b j ∧ K (f a b) j r)
    (hq : ∀ a m, Spec g.toGrammar p.toTerm w i a m →
      Preserves g.toGrammar w q.toTerm m fun b => K (f a b)) :
    Preserves g.toGrammar w (AppTerm.map2 f p q).toTerm i K := by
  refine .bind (hp.congr hi fun a m hs r => ?_) fun _ a m ha =>
    (Preserves.map_iff (ha.bounds hi).2).mpr (hq a m (soundness hi ha))
  constructor
  · rintro ⟨_, j, h, hK⟩
    obtain ⟨b, _, hb, h⟩ := Spec.bind_iff.mp h
    obtain ⟨rfl, rfl, -⟩ := Spec.pure_iff.mp h
    exact ⟨b, _, hb, hK⟩
  · rintro ⟨b, j, hb, hK⟩
    exact ⟨_, j, Spec.bind_iff.mpr ⟨b, j, hb, Spec.pure_iff.mpr ⟨rfl, rfl, hb.bounds.2⟩⟩, hK⟩

private theorem Preserves.token {l : Label} {f : T → Bool} {K : Observation T R} :
    Preserves g.toGrammar w (AppTerm.token l f).toTerm i K :=
  (Lossless.satisfy l f i fun _ _ => True).preserves fun _ _ _ _ => trivial

private theorem Returns.map2_recoverable {l : Label} {h : T → Bool} {f : T → B → C}
    (hw : ∀ t, w[i]? = some t → h t = false) :
    ∃ log, Returns g.toGrammar (AppTerm.map2 f (.token l h) q).toTerm w i (log, .recoverable) :=
  let ⟨log, hr⟩ := Returns.satisfy_recoverable hw
  ⟨log, hr.bind_recoverable _⟩

end Map2

/-! ## The chunks as a relation -/

section

variable {R : Type} {w : Array Char} {i j : Nat}

private abbrev StringSpec {A : Type} (p : AppTerm Char StringRule A) : Rel Char A :=
  Spec stringGrammar.toGrammar p.toTerm

private abbrev StringPreserves {A : Type} (w : Array Char) (p : AppTerm Char StringRule A) (i : Nat)
    (K : Observation A R) : Prop :=
  Preserves stringGrammar.toGrammar w p.toTerm i K

private theorem token_iff {l : Label} {f : Char → Bool} {c : Char} :
    StringSpec (.token l f) w i c j ↔ w[i]? = some c ∧ f c = true ∧ j = i + 1 :=
  Spec.satisfy_iff

private theorem char_iff {c d : Char} :
    StringSpec (char c) w i d j ↔ w[i]? = some c ∧ d = c ∧ j = i + 1 := by
  rw [char, token_iff]
  constructor
  · rintro ⟨hw, h, rfl⟩
    obtain rfl : d = c := by simpa using h
    exact ⟨hw, rfl, rfl⟩
  · rintro ⟨hw, rfl, rfl⟩
    exact ⟨hw, by simp, rfl⟩

private theorem raws_iff {cs : List Char} :
    StringSpec (.rule .raws) w i cs j ↔
      StringSpec (.map2 List.cons raw (.rule .raws)) w i cs j ∨ cs = [] ∧ j = i ∧ i ≤ w.size :=
  (Spec.rule_iff ..).trans (Spec.orElse_iff.trans (or_congr_right Spec.pure_iff))

private theorem chunks_iff {xs : List Chunk} :
    StringSpec (.rule .chunks) w i xs j ↔
      StringSpec (.map2 List.cons (.orElse run1 escape) (.rule .chunks)) w i xs j ∨
        xs = [] ∧ j = i ∧ i ≤ w.size :=
  (Spec.rule_iff ..).trans (Spec.orElse_iff.trans (or_congr_right Spec.pure_iff))

private theorem escape_start {x : Chunk} (h : StringSpec escape w i x j) : w[i]? = some '\\' := by
  obtain ⟨_, _, _, h, -⟩ := Spec.map2_iff.mp h
  exact (char_iff.mp h).1

/-- **Chunks can be merged.** If a run stops before another raw character, it could as well have
read that character and the rest of the next run. The decoded string stays the same. -/
private theorem merge {c : Char} {xs : List Chunk} (hw : w[i]? = some c) (hc : isRaw c = true)
    (h : StringSpec (.rule .chunks) w i xs j) (hj : w[j]? = some '"') :
    ∃ cs m ys, StringSpec (.rule .raws) w (i + 1) cs m ∧ StringSpec (.rule .chunks) w m ys j ∧
      decode xs = c :: cs ++ decode ys := by
  rcases chunks_iff.mp h with h | ⟨-, rfl, -⟩
  · obtain ⟨x, m, ys, hx, hys, rfl⟩ := Spec.map2_iff.mp h
    rcases Spec.orElse_iff.mp hx with hx | hx
    · obtain ⟨d, _, cs, hd, hcs, rfl⟩ := Spec.map2_iff.mp hx
      obtain ⟨hd', -, rfl⟩ := token_iff.mp hd
      cases hw.symm.trans hd'
      exact ⟨cs, m, ys, hcs, hys, by simp [decode, Chunk.chars]⟩
    · cases hw.symm.trans (escape_start hx)
      simp [isRaw] at hc
  · cases hw.symm.trans hj
    simp [isRaw] at hc

/-! ## Completeness for the decoded string -/

/-- What can be observed after the characters `s`, if more chunks and a closing quote follow. `F`
observes all the characters up to the quote, and its position. -/
private def rest (w : Array Char) (F : Observation (List Char) R) : Observation (List Char) R :=
  fun s m r => ∃ xs j, StringSpec (.rule .chunks) w m xs j ∧ w[j]? = some '"' ∧
    F (s ++ decode xs) j r

/-- The rest of a run. This is the only choice where the parser discards something that leads on. -/
private theorem raws_preserves (F : Observation (List Char) R) (s : List Char) (hi : i ≤ w.size) :
    StringPreserves w (.rule .raws) i fun cs => rest w F (s ++ cs) := by
  induction hd : w.size - i using Nat.strongRecOn generalizing i s with
  | ind d ih =>
    subst hd
    refine .rule (.orElse_of_covered (.map2 hi .token fun c m hc => ?_) (.pure ..) ?_)
    · have hm := hc.bounds.2
      obtain ⟨-, -, rfl⟩ := token_iff.mp hc
      simpa using ih _ (by omega) (s ++ [c]) hm rfl
    · by_cases h : ∃ c, w[i]? = some c ∧ isRaw c = true
      · obtain ⟨c, hw, hc⟩ := h
        refine .inl fun r ⟨_, _, hs, xs, j, hxs, hj, hF⟩ => ?_
        obtain ⟨rfl, rfl, -⟩ := Spec.pure_iff.mp hs
        obtain ⟨cs, m, ys, hcs, hys, e⟩ := merge hw hc hxs hj
        exact ⟨c :: cs, m, Spec.map2_iff.mpr ⟨c, _, cs, token_iff.mpr ⟨hw, hc, rfl⟩, hcs, rfl⟩,
          ys, j, hys, hj, by simpa [e] using hF⟩
      · exact .inr (Returns.map2_recoverable fun c hw => by simpa using fun hc => h ⟨c, hw, hc⟩)

private theorem chunk_preserves (F : Observation (List Char) R) (s : List Char) (hi : i ≤ w.size) :
    StringPreserves w (.orElse run1 escape) i fun x => rest w F (s ++ x.chars) := by
  refine .orElse_of_covered (.map2 hi .token fun c m hc => ?_)
    (.map2 hi .token fun _ _ _ => .token) ?_
  · simpa [Chunk.chars] using raws_preserves F (s ++ [c]) hc.bounds.2
  · by_cases h : w[i]? = some '\\'
    · exact .inr (Returns.map2_recoverable fun c hw => by cases h.symm.trans hw; rfl)
    · exact .inl fun _ ⟨_, _, hs, _⟩ => (h (escape_start hs)).elim

private theorem chunks_preserves (F : Observation (List Char) R) (s : List Char)
    (hi : i ≤ w.size) :
    StringPreserves w (.rule .chunks) i
      fun xs j r => w[j]? = some '"' ∧ F (s ++ decode xs) j r := by
  induction hd : w.size - i using Nat.strongRecOn generalizing i s with
  | ind d ih =>
    subst hd
    refine .rule (.orElse_of_covered (.map2 hi ?_ fun x m hx => ?_) (.pure ..) ?_)
    · exact (chunk_preserves F s hi).congr hi fun _ _ _ _ => by simp [rest, decode]
    · have hm := hx.bounds.2
      have hlt : i < m := by
        rcases Spec.orElse_iff.mp hx with h | h <;>
          obtain ⟨_, _, _, h, h', -⟩ := Spec.map2_iff.mp h <;>
          obtain ⟨-, -, rfl⟩ := token_iff.mp h <;>
          exact h'.bounds.1
      simpa [decode] using ih _ (by omega) (s ++ x.chars) hm rfl
    · by_cases h : w[i]? = some '"'
      · obtain ⟨_, h₁⟩ := Returns.map2_recoverable (g := stringGrammar) (l := "character")
          (h := isRaw) (f := fun c cs => Chunk.run (c :: cs)) (q := .rule .raws)
          fun c hw => by cases h.symm.trans hw; rfl
        obtain ⟨_, h₂⟩ := Returns.map2_recoverable (g := stringGrammar) (l := '\\'.toString)
          (h := (· == '\\')) (f := fun _ c => Chunk.escape c) (q := .token "escape" isEscape)
          fun c hw => by cases h.symm.trans hw; rfl
        exact .inr ⟨_, (h₁.orElse_recoverable h₂).bind_recoverable _⟩
      · refine .inl fun _ ⟨_, _, hs, hq, _⟩ => ?_
        obtain ⟨-, rfl, -⟩ := Spec.pure_iff.mp hs
        exact (h hq).elim

/-- **Nothing is lost that can be observed from the decoded string and the stop position**, on every
input and from every position. The whole input need not be read, because the closing quote decides
where the literal ends. -/
theorem string_preserves (K : Observation (List Char) R) (hi : i ≤ w.size) :
    Preserves stringGrammar.toGrammar w string.toTerm i fun chunks => K (decode chunks) := by
  refine .map2 hi .token fun _ m hq => .map2 hq.bounds.2 ?_ fun _ _ _ => .token
  refine (chunks_preserves (fun s j => K s (j + 1)) [] hq.bounds.2).congr hq.bounds.2 ?_
  intro xs j _ r
  constructor
  · rintro ⟨_, _, h, hK⟩
    obtain ⟨hw, -, rfl⟩ := char_iff.mp h
    exact ⟨hw, hK⟩
  · rintro ⟨hw, hK⟩
    exact ⟨_, _, char_iff.mpr ⟨hw, rfl, rfl⟩, hK⟩

/-- For the whole input: the parser returns, and it is complete for the decoded string. -/
theorem string_complete (w : Array Char) :
    (∃ x, Returns stringGrammar.toGrammar string.toTerm w 0 x) ∧
      ObservationComplete stringGrammar.toGrammar w string.toTerm 0
        fun chunks j s => j = w.size ∧ decode chunks = s :=
  have h := string_preserves (fun s j r => j = w.size ∧ s = r) (Nat.zero_le w.size)
  let ⟨_, _, hr, _⟩ := h.decides
  ⟨⟨_, hr⟩, h.complete⟩

/-- **The parser that decodes its result agrees with the relation**, for the value and the position,
also where the input goes on after the literal. -/
theorem decoded_iff (hi : i ≤ w.size) (s : List Char) :
    Finds stringGrammar.toGrammar decoded.toTerm w i s j ↔
      Spec stringGrammar.toGrammar decoded.toTerm w i s j := by
  refine ⟨Finds.spec hi, fun h => ?_⟩
  have hp : Preserves stringGrammar.toGrammar w decoded.toTerm i fun s j r => (s, j) = r :=
    (Preserves.map_iff hi).mpr (string_preserves (fun s j r => (s, j) = r) hi)
  obtain ⟨_, _, hf, e⟩ := hp.complete (s, j) ⟨s, j, h, rfl⟩
  cases e
  exact hf

end

/-! ## What fails -/

section Counterexamples

/-- The literal "abc", with its quotes. -/
private def abc : Array Char := #['"', 'a', 'b', 'c', '"']

private theorem raws_nil {w : Array Char} {i : Nat} (hi : i ≤ w.size) :
    StringSpec (.rule .raws) w i [] i :=
  raws_iff.mpr (.inr ⟨rfl, rfl, hi⟩)

private theorem raws_cons {w : Array Char} {i j : Nat} {c : Char} {cs : List Char}
    (hw : w[i]? = some c) (hc : isRaw c = true) (h : StringSpec (.rule .raws) w (i + 1) cs j) :
    StringSpec (.rule .raws) w i (c :: cs) j :=
  raws_iff.mpr (.inl (Spec.map2_iff.mpr ⟨c, _, cs, token_iff.mpr ⟨hw, hc, rfl⟩, h, rfl⟩))

private theorem chunks_nil {w : Array Char} {i : Nat} (hi : i ≤ w.size) :
    StringSpec (.rule .chunks) w i [] i :=
  chunks_iff.mpr (.inr ⟨rfl, rfl, hi⟩)

private theorem chunks_run {w : Array Char} {i j m : Nat} {c : Char} {cs : List Char}
    {xs : List Chunk} (hw : w[i]? = some c) (hc : isRaw c = true)
    (h : StringSpec (.rule .raws) w (i + 1) cs m) (hx : StringSpec (.rule .chunks) w m xs j) :
    StringSpec (.rule .chunks) w i (.run (c :: cs) :: xs) j :=
  chunks_iff.mpr (.inl (Spec.map2_iff.mpr ⟨_, m, xs, Spec.orElse_iff.mpr (.inl
    (Spec.map2_iff.mpr ⟨c, _, cs, token_iff.mpr ⟨hw, hc, rfl⟩, h, rfl⟩)), hx, rfl⟩))

private theorem abc_of_chunks {xs : List Chunk} (h : StringSpec (.rule .chunks) abc 1 xs 4) :
    StringSpec string abc 0 xs abc.size :=
  Spec.map2_iff.mpr ⟨'"', 1, xs, char_iff.mpr ⟨rfl, rfl, rfl⟩,
    Spec.map2_iff.mpr ⟨xs, 4, '"', h, char_iff.mpr ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩

private theorem abc_whole : StringSpec string abc 0 [.run ['a', 'b', 'c']] abc.size :=
  abc_of_chunks (chunks_run rfl rfl (raws_cons rfl rfl (raws_cons rfl rfl (raws_nil (by decide))))
    (chunks_nil (by decide)))

private theorem abc_split : StringSpec string abc 0 [.run ['a', 'b'], .run ['c']] abc.size :=
  abc_of_chunks (chunks_run rfl rfl (raws_cons rfl rfl (raws_nil (by decide)))
    (chunks_run rfl rfl (raws_nil (by decide)) (chunks_nil (by decide))))

private theorem Lossless.of_map {T : Type} {N : Type → Type} {A B : Type} {g : Grammar T N}
    {w : Array T} {i : Nat} {t : Term T N A} {f : A → B} {C : Needed B}
    (h : Lossless g w (t.map f) i C) : Lossless g w t i (.before g w (fun a => .pure (f a)) C) := by
  cases h with
  | bind h _ => exact h

/-- **The chunks are not complete.** -/
theorem chunks_not_complete :
    ∃ w, ¬ ResultComplete stringGrammar.toGrammar w string.toTerm 0 (.all w) := by
  refine ⟨abc, fun h => ?_⟩
  have := (h _ _ abc_whole rfl).unique (h _ _ abc_split rfl)
  simp at this

/-- `Lossless` fails, even if the result is decoded, and although `decoded_iff` holds. -/
theorem decoded_not_lossless :
    ∃ w, ¬ Lossless stringGrammar.toGrammar w decoded.toTerm 0 (.all w) := by
  refine ⟨abc, fun h => ?_⟩
  have needed (xs : List Chunk) : Needed.before stringGrammar.toGrammar abc
      (fun a => .pure (decode a)) (.all abc) xs abc.size :=
    ⟨_, _, Spec.pure_iff.mpr ⟨rfl, rfl, Nat.le_refl _⟩, rfl⟩
  simpa using (Lossless.of_map h).unique abc_whole (needed _) abc_split (needed _)

/-- So no table makes the grammar satisfy `OrderedLL1`. -/
theorem decoded_not_orderedLL1 : ¬ OrderedLL1 stringGrammar decoded := fun h =>
  let ⟨w, hw⟩ := decoded_not_lossless
  hw (h.lossless w)

end Counterexamples

/-! ## Examples -/

private def parse (s : String) : Option (List Char × Nat) :=
  match run stringGrammar.toGrammar 20 decoded.toTerm s.toList.toArray 0 with
  | some (_, .success cs j) => some (cs, j)
  | _ => none

#guard parse "\"abc\"" == some (['a', 'b', 'c'], 5)
#guard parse "\"a\\n\\\"b\", 1" == some (['a', '\n', '"', 'b'], 8)
#guard parse "\"abc" == none
#guard parse "\"\\x\"" == none

end Sectio
