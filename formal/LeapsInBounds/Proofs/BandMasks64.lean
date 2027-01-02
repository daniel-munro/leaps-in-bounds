module

/- The 3 × 7 specialization uses a larger radix. Adapted with OpenAI Codex
   from Leaps in Bounds (BandMasks18), under the repository MIT licence. -/

/- Adapted from MapFoldingMasks by the Leaps in Bounds contributors.
   Use radix 64 for all twenty-one cells of the map. -/

public import LeapsInBounds.Proofs.Strip64Intervals

@[expose] public section

namespace LeapsInBounds.Proofs.BandMasks64

open MapFoldingEnumeration Strip64Packed Strip64Intervals

/-! Use one bit for each insertion gap, with bit zero left unused. -/

def lowBits (n : ℕ) : ℕ := 2^n - 1

def intervalBits (lo hi : ℕ) : ℕ := lowBits (hi+1) ^^^ lowBits (lo+1)

private theorem intervalBits_spec (lo hi i : ℕ) (h : lo ≤ hi) :
    (intervalBits lo hi).testBit i = gapInside i lo hi := by
  simp only [intervalBits, lowBits, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, gapInside]
  by_cases h₁ : i ≤ lo
  · have h₂ : i ≤ hi := h₁.trans h
    simp [show ¬ lo < i by omega, show i < lo+1 by omega, show i < hi+1 by omega]
  · have hl : lo < i := by omega
    by_cases h₂ : i ≤ hi
    · simp [hl, h₂, show ¬ i < lo+1 by omega, show i < hi+1 by omega]
    · simp [h₂, show ¬ i < lo+1 by omega, show ¬ i < hi+1 by omega]

def filterBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => filterBits f n ||| (if f n then 2^n else 0)

private theorem filterBits_spec (f : ℕ → Bool) (n i : ℕ) :
    (filterBits f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [filterBits]
  | succ n ih =>
    simp only [filterBits, Nat.testBit_or, ih]
    rcases lt_trichotomy i n with h | rfl | h
    · have hne : n ≠ i := by omega
      cases hf : f n <;> cases hfi : f i <;> simp [h, hne, show i < n+1 by omega]
    · cases f i <;> simp
    · have hn : ¬ i < n := by omega
      have hn' : ¬ i < n+1 := by omega
      have hne : n ≠ i := by omega
      cases f n <;> simp [hn, hn', hne]

def ruleBits (rule : Rule) (enc place width : ℕ) : ℕ :=
  if rule.a < place && rule.b == place && rule.c < place && rule.d < place then
    let a := enc / rule.a % 64
    let c := enc / rule.c % 64
    let d := enc / rule.d % 64
    if a != c && a != d then
      let interval := intervalBits (min c d) (max c d)
      if inside a (min c d) (max c d) then interval else lowBits width ^^^ interval
    else filterBits (insertionOK rule enc place) width
  else filterBits (insertionOK rule enc place) width

private theorem restrict_mask_eq (rule : Rule) (enc place width : ℕ) (gaps : List ℕ)
    (hi : ∀ i ∈ gaps, i < width) :
    (gaps.filter fun i => (ruleBits rule enc place width).testBit i) =
      restrict rule enc place gaps := by
  unfold restrict
  split
  · rename_i h
    simp only [ruleBits, h, ite_true]
    split
    · apply List.filter_congr
      intro i hg
      have hi' := hi i hg
      split <;> rename_i hs <;>
        simp [hs, intervalBits_spec _ _ _ (min_le_max ..), lowBits, hi']
    · apply List.filter_congr
      intro i hg
      simp [filterBits_spec, hi i hg]
  · rename_i h
    simp only [ruleBits, h]
    apply List.filter_congr
    intro i hg
    simp [filterBits_spec, hi i hg]

def meetRules (stage : List Rule) (enc place width : ℕ) : ℕ → ℕ
  | keep => stage.foldl (fun bits r => bits &&& ruleBits r enc place width) keep

private theorem meetRules_filter (stage : List Rule) (gaps : List ℕ)
    (enc place width keep : ℕ) (hi : ∀ i ∈ gaps, i < width) :
    (gaps.filter fun i => (meetRules stage enc place width keep).testBit i) =
      allowed stage enc place (gaps.filter fun i => keep.testBit i) := by
  induction stage generalizing keep with
  | nil => rfl
  | cons r rest ih =>
    change (gaps.filter fun i =>
      (meetRules rest enc place width (keep &&& ruleBits r enc place width)).testBit i) =
      allowed rest enc place (restrict r enc place (gaps.filter fun i => keep.testBit i))
    rw [ih, ← restrict_mask_eq r enc place width _ (fun i hi' => hi i (List.mem_filter.mp hi').1)]
    congr 1
    simp only [List.filter_filter, Nat.testBit_and, Bool.and_comm]

def maskedAllowed (stage : List Rule) (depth enc place : ℕ) : List ℕ :=
  let mask := meetRules stage enc place (depth+1) (lowBits (depth+1))
  (List.range' 1 depth).filter (fun gap => mask.testBit gap)

theorem maskedAllowed_eq (stage : List Rule) (depth enc place : ℕ) :
    maskedAllowed stage depth enc place = allowed stage enc place (List.range' 1 depth) := by
  have h (gap : ℕ) (hg : gap ∈ List.range' 1 depth) : gap < depth+1 := by
    have := (List.mem_range'_1.mp hg).2
    omega
  rw [maskedAllowed, meetRules_filter _ _ _ _ _ _ h]
  congr 1
  apply List.filter_eq_self.mpr
  intro gap hg
  simp [lowBits, h gap hg]

def maskedCount : List (List Rule) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 1
  | [tests], depth, enc, place => (maskedAllowed tests depth enc place).length
  | tests :: next :: rest, depth, enc, place =>
    ((maskedAllowed tests depth enc place).map fun r =>
      maskedCount (next :: rest) (depth + 1) (raisePacked depth enc r + r * place) (place * 64)).sum

theorem maskedCount_eq (tests : List (List Rule)) (depth enc place : ℕ) :
    maskedCount tests depth enc place = countGaps tests depth enc place := by
  induction tests generalizing depth enc place with
  | nil => rfl
  | cons stage rest ih =>
    cases rest with
    | nil => simp only [maskedCount, countGaps, maskedAllowed_eq]
    | cons next rest =>
      simp only [maskedCount, countGaps, maskedAllowed_eq, children, List.map_map, Function.comp_def, ih]

theorem assembleMasked (front suffix : List (List Rule)) (depth place : ℕ)
    (blocks : List (List ℕ × ℕ)) (total : ℕ)
    (hd : 1 + front.length = depth) (hp : 64 * 64^front.length = place)
    (hf : frontier front 1 0 64 = blocks.flatMap Prod.fst)
    (hc : BlockCounts (fun xs => (xs.map fun x => maskedCount suffix depth x place).sum) blocks)
    (ht : (blocks.map Prod.snd).sum = total) :
    countGaps (front ++ suffix) 1 0 64 = total := by
  simp only [maskedCount_eq] at hc
  exact assemble front suffix depth place blocks total hd hp hf hc ht

end LeapsInBounds.Proofs.BandMasks64
