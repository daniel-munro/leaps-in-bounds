module

public import LeapsInBounds.Proofs.MapFoldingExtension
public import LeapsInBounds.Proofs.MapFoldingTranspose
public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingExtension
open LeapsInBounds.Folding
open LeapsInBounds.Proofs

theorem from_4_4 (a b : ℕ) : 300608 * 2^(a+b) ≤ count (4+a) (4+b) := by
  have h1 := count_pow 4 3 b (by decide)
  rw [MapFoldingParallel.FourByFour.exact_4_4] at h1
  have htrans := MapFoldingTranspose.count_transpose 4 (4+b)
  have h2 := count_pow (4+b) 3 a (by omega)
  rw [← htrans] at h2
  have h3 : 2^a * (2^b * 300608) ≤ count (4+b) (4+a) :=
    (Nat.mul_le_mul_left (2^a) h1).trans h2
  rw [MapFoldingTranspose.count_transpose] at h3
  simpa [pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h3


theorem lower_4_13 : LowerBound 4 13 153911296 := from_4_4 0 9
theorem lower_4_14 : LowerBound 4 14 307822592 := from_4_4 0 10
theorem lower_4_15 : LowerBound 4 15 615645184 := from_4_4 0 11
theorem lower_4_16 : LowerBound 4 16 1231290368 := from_4_4 0 12
theorem lower_4_17 : LowerBound 4 17 2462580736 := from_4_4 0 13
theorem lower_4_18 : LowerBound 4 18 4925161472 := from_4_4 0 14
theorem lower_5_11 : LowerBound 5 11 76955648 := from_4_4 1 7
theorem lower_5_12 : LowerBound 5 12 153911296 := from_4_4 1 8
theorem lower_5_13 : LowerBound 5 13 307822592 := from_4_4 1 9
theorem lower_5_14 : LowerBound 5 14 615645184 := from_4_4 1 10
theorem lower_5_15 : LowerBound 5 15 1231290368 := from_4_4 1 11
theorem lower_5_16 : LowerBound 5 16 2462580736 := from_4_4 1 12
theorem lower_5_17 : LowerBound 5 17 4925161472 := from_4_4 1 13
theorem lower_5_18 : LowerBound 5 18 9850322944 := from_4_4 1 14
theorem lower_6_9 : LowerBound 6 9 38477824 := from_4_4 2 5
theorem lower_6_10 : LowerBound 6 10 76955648 := from_4_4 2 6
theorem lower_6_11 : LowerBound 6 11 153911296 := from_4_4 2 7
theorem lower_6_12 : LowerBound 6 12 307822592 := from_4_4 2 8
theorem lower_6_13 : LowerBound 6 13 615645184 := from_4_4 2 9
theorem lower_6_14 : LowerBound 6 14 1231290368 := from_4_4 2 10
theorem lower_6_15 : LowerBound 6 15 2462580736 := from_4_4 2 11
theorem lower_6_16 : LowerBound 6 16 4925161472 := from_4_4 2 12
theorem lower_6_17 : LowerBound 6 17 9850322944 := from_4_4 2 13
theorem lower_6_18 : LowerBound 6 18 19700645888 := from_4_4 2 14
theorem lower_7_8 : LowerBound 7 8 38477824 := from_4_4 3 4
theorem lower_7_9 : LowerBound 7 9 76955648 := from_4_4 3 5
theorem lower_7_10 : LowerBound 7 10 153911296 := from_4_4 3 6
theorem lower_7_11 : LowerBound 7 11 307822592 := from_4_4 3 7
theorem lower_7_12 : LowerBound 7 12 615645184 := from_4_4 3 8
theorem lower_7_13 : LowerBound 7 13 1231290368 := from_4_4 3 9
theorem lower_7_14 : LowerBound 7 14 2462580736 := from_4_4 3 10
theorem lower_7_15 : LowerBound 7 15 4925161472 := from_4_4 3 11
theorem lower_7_16 : LowerBound 7 16 9850322944 := from_4_4 3 12
theorem lower_7_17 : LowerBound 7 17 19700645888 := from_4_4 3 13
theorem lower_7_18 : LowerBound 7 18 39401291776 := from_4_4 3 14
end LeapsInBounds.Proofs.MapFoldingExtension
