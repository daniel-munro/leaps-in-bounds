module
public import LeapsInBounds.Proofs.BandFourSix.Sparse
import all LeapsInBounds.Proofs.BandMasks64

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
open LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

/-- A single interval irrespective of which end is leftmost. -/
private theorem flipInterval (c d : ℕ) :
    intervalBits c d = intervalBits (min c d) (max c d) := by
  rcases le_total c d with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,intervalBits,intervalBits,Nat.xor_comm]

private theorem insideBit (a c d : ℕ) (h : (a != c && a != d) = true) :
    ((intervalBits c d &&& 2^a) != 0) = inside a (min c d) (max c d) := by
  simp only [Bool.and_eq_true,bne_iff_ne] at h
  have eq (x : ℕ) : ((x &&& 2^a) != 0) = x.testBit a := by
    have e : (x &&& 2^a) = 0 ↔ x.testBit a = false := by
      constructor
      · intro ha
        simpa using congrArg (fun t : ℕ => t.testBit a) ha
      · intro ha
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases same : a = i
        · subst i;simp [ha]
        · simp [same]
    rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,e,Bool.not_eq_false]
  rw [eq,flipInterval,intervalBits_spec _ _ _ min_le_max]
  unfold inside gapInside
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

def mask (r : Rule) (x p w : ℕ) : ℕ :=
  if r.a < p && r.b == p && r.c < p && r.d < p then
    let a := x / r.a % 64
    let c := x / r.c % 64
    let d := x / r.d % 64
    if a != c && a != d then
      let i := intervalBits c d
      if (i &&& 2^a) != 0 then i else lowBits w ^^^ i
    else filterBits (insertionOK r x p) w
  else filterBits (insertionOK r x p) w

theorem mask_eq (r : Rule) (x p w : ℕ) : mask r x p w = ruleBits r x p w := by
  unfold mask ruleBits
  dsimp only
  split
  · split
    · rename_i h
      rw [insideBit _ _ _ h,flipInterval (x / r.c % 64) (x / r.d % 64)]
    · rfl
  · rfl

def pass : List Rule → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _, bits => bits
  | r :: rs, enc, place, width, bits =>
    if bits = 0 then 0 else
      pass rs enc place width (bits &&& mask r enc place width)
theorem pass_eq (rs : List Rule) (x p w k : ℕ) :
    pass rs x p w k = scan rs x p w k := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => simp only [pass,scan,mask_eq,ih]

def core : List (List Rule) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 1
  | [tests], d, enc, place =>
    gaps (pass tests enc place (d+1) (lowBits (d+1))) d (fun _ => 1)
  | tests :: next :: rest, d, enc, place =>
    gaps (pass tests enc place (d+1) (lowBits (d+1))) d (fun r =>
      core (next :: rest) (d+1) (parallel d enc r + r*place) (place*64))

theorem core_eq (tests : List (List Rule)) (d enc place : ℕ) :
    core tests d enc place = sparse tests d enc place := by
  induction tests generalizing d enc place with
  | nil => rfl
  | cons stage rest ih =>
    cases rest with
    | nil => simp only [sparse,core,pass_eq]
    | cons next rest => simp only [sparse,core,pass_eq,ih]
end LeapsInBounds.Proofs.BandFourSix
