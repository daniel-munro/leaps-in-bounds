module
public import LeapsInBounds.Proofs.BandThreeSeven.Parallel
public import LeapsInBounds.Proofs.BandThreeSeven.Packed

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
set_option maxHeartbeats 2000000


/-- Discard the rest of a stage as soon as no gap remains. -/
def scan : List Rule → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _, bits => bits
  | r :: rs, enc, place, width, bits =>
    if bits = 0 then 0 else
      scan rs enc place width (bits &&& ruleBits r enc place width)

theorem scan_eq (rs : List Rule) (enc place width bits : ℕ) :
    scan rs enc place width bits = meetRules rs enc place width bits := by
  induction rs generalizing bits with
  | nil => rfl
  | cons r rs ih =>
    have z (L : List Rule) : scan L enc place width 0 = 0 := by cases L <;> simp [scan]
    rw [scan]
    change _ = meetRules rs enc place width (bits &&& ruleBits r enc place width)
    rw [← ih]
    split
    · subst bits
      simp [z]
    · rfl

/-- Only visit set bits, bypassing the construction of the gap list. -/
def scanGaps (mask : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| n+1 =>
    scanGaps mask f n +
      if (mask &&& 2^(n+1)) = 0 then 0 else f (n+1)

private theorem blank (mask i : ℕ) :
    (mask &&& 2^i) = 0 ↔ mask.testBit i = false := by
  constructor
  · intro h
    simpa using congrArg (fun t : ℕ => t.testBit i) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst i;simp [h]
    · simp [same]

theorem scanGaps_eq (mask : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    scanGaps mask f d =
      (((List.range' 1 d).filter (fun i => mask.testBit i)).map f).sum := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [scanGaps,ih,List.range'_concat]
    simp only [List.filter_append, List.map_append, List.sum_append,
      List.filter_cons,List.filter_nil,blank]
    cases e : mask.testBit (d+1) <;> simp [Nat.add_comm 1 d,e]

def weighted (mask d : ℕ) (f : ℕ → ℕ) :=
  if mask = 0 then 0 else scanGaps mask f d

theorem weighted_eq (mask d : ℕ) (f : ℕ → ℕ) :
    weighted mask d f = (((List.range' 1 d).filter (fun i => mask.testBit i)).map f).sum := by
  unfold weighted
  split
  · subst mask; simp
  · exact scanGaps_eq _ _ _

def quick : List (List Rule) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 1
  | [tests], d, enc, place =>
    weighted (scan tests enc place (d+1) (lowBits (d+1))) d (fun _ => 1)
  | tests :: next :: rest, d, enc, place =>
    weighted (scan tests enc place (d+1) (lowBits (d+1))) d (fun r =>
      quick (next :: rest) (d+1) (parallel d enc r + r*place) (place*64))

private theorem ones_count (L : List ℕ) : (L.map fun _ => 1).sum = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]

theorem quick_eq (tests : List (List Rule)) (d enc place : ℕ) :
    quick tests d enc place = maskedCount tests d enc place := by
  induction tests generalizing d enc place with
  | nil => rfl
  | cons stage rest ih =>
    cases rest with
    | nil => simp only [quick,maskedCount,maskedAllowed,scan_eq,weighted_eq,ones_count]
    | cons next rest =>
      simp only [quick,maskedCount,maskedAllowed,scan_eq,weighted_eq,parallel_eq,ih]

def swift (x : ℕ) := quick back 9 x 18014398509481984


end LeapsInBounds.Proofs.BandThreeSeven
