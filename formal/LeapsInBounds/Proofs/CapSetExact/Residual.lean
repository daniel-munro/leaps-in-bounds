import LeapsInBounds.Proofs.CapSetExact.FourDefs

namespace LeapsInBounds.Proofs.CapSetExact.Internal.Four
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000
open LeapsInBounds.Proofs.CapSetExact.CapMask LeapsInBounds.CapSet Finset

/-- For a point in the third slice, this row gives the permitted points in the second. -/
def row (i : ℕ) : ℕ := [
  113549310, 57823227, 94973949, 31167423, 74434815, 45589887, 104395767, 59668959,
  89486831, 133915215, 133019943, 133616791, 117239241, 66992100, 100490194,
  132062329, 125683516, 129936058, 20970929, 77592284, 39844714, 120028790,
  127008539, 122355373, 31977358, 83082979, 49012565][i]?.getD 0

/-- Every bit in the table agrees with the seam's cross-slice line test. -/
theorem row_correct : ∀ i j : Fin 27,
    mem (row i) j = !mem paraboloid (third 3 i j) := by decide

/-- Each hex digit gives the Hamming weight of its position from the right, starting at zero. -/
private def nibbleWeight (x : ℕ) : ℕ := (0x4332322132212110 >>> (4 * (x % 16))) % 16

/-- Count two nibbles and a single bit in a nine-bit block. -/
private def weight9 (x : ℕ) : ℕ :=
  let v := x % 512
  nibbleWeight v + nibbleWeight (v >>> 4) + (v >>> 8)

/-- The packed weight table counts exactly the nine visible bits. -/
private theorem weight9_eq (x : ℕ) : weight9 x = ((List.range 9).filter (mem x)).length := by
  have tab : ∀ i : Fin 512, weight9 i = ((List.range 9).filter (mem i)).length := by decide
  let i : Fin 512 := ⟨x % 512, Nat.mod_lt _ (by decide)⟩
  have same : (List.range 9).filter (mem i) = (List.range 9).filter (mem x) := by
    apply List.filter_congr
    intro k hk
    have h : k < 9 := List.mem_range.mp hk
    change (x % 2^9).testBit k = x.testBit k
    rw [Nat.testBit_mod_two_pow]; simp [h]
  simpa [weight9, i] using (tab i).trans (congrArg List.length same)

/-- Count a pool by reading three disjoint nine-bit fields. -/
private def poolCard (m : ℕ) : ℕ := weight9 m + weight9 (m >>> 9) + weight9 (m >>> 18)

/-- The faster count agrees with the shared seam on every natural number mask. -/
private theorem poolCard_eq (m : ℕ) : poolCard m = card 3 m := by
  have split : List.range (3^3) = List.range 9 ++ (List.range 9).map (9+·) ++
      (List.range 9).map (18+·) := by decide
  have shifted (s : ℕ) : mem (m >>> s) = fun i => m.testBit (s+i) :=
    funext fun _ => Nat.testBit_shiftRight m
  rw [LeapsInBounds.Proofs.CapSetExact.CapMask.card, split]
  simp only [poolCard, weight9_eq, List.filter_append, List.length_append, List.filter_map,
    List.length_map, Function.comp_def, shifted, mem]

/-- A pool of nine points also bounds a cap by eight when the whole pool contains a line. -/
def atMostEight (m : ℕ) : Bool := card 3 m ≤ 8 || (card 3 m == 9 && !isCap 3 m)

/-- Two nonzero indices besides the origin leave room for at most eight cap points. -/
theorem threeRows : ∀ i : Fin 27, ∀ j : Fin i.val, 0 < j.val →
    atMostEight (row 0 &&& row i &&& row j) := by decide

/-- Three nonzero indices besides the origin leave at most six points. -/
theorem fourRows : ∀ i : Fin 27, ∀ j : Fin i.val, ∀ k : Fin j.val, 0 < k.val →
    card 3 (row 0 &&& row i &&& row j &&& row k) ≤ 6 := by
  simp only [← poolCard_eq]
  decide

/-- Four nonzero indices besides the origin leave at most five points. -/
theorem fiveRows : ∀ i : Fin 27, ∀ j : Fin i.val, ∀ k : Fin j.val, ∀ l : Fin k.val, 0 < l.val →
    card 3 (row 0 &&& row i &&& row j &&& row k &&& row l) ≤ 5 := by
  simp only [← poolCard_eq]
  decide

end LeapsInBounds.Proofs.CapSetExact.Internal.Four
