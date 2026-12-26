module

public import LeapsInBounds.Proofs.MapFoldingExtension
public import LeapsInBounds.Proofs.MapFoldingTranspose
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingExtension
open LeapsInBounds.Folding
open LeapsInBounds.Proofs

theorem from_3_5 (a b : ℕ) : 201240 * 2^(a+b) ≤ count (3+a) (5+b) := by
  have h1 := count_pow 3 4 b (by decide)
  rw [MapFoldingParallel.ThreeByFive.exact_3_5] at h1
  have htrans := MapFoldingTranspose.count_transpose 3 (5+b)
  have h2 := count_pow (5+b) 2 a (by omega)
  rw [← htrans] at h2
  have h3 : 2^a * (2^b * 201240) ≤ count (5+b) (3+a) :=
    (Nat.mul_le_mul_left (2^a) h1).trans h2
  rw [MapFoldingTranspose.count_transpose] at h3
  simpa [pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h3


theorem lower_3_16 : LowerBound 3 16 412139520 := from_3_5 0 11
theorem lower_3_17 : LowerBound 3 17 824279040 := from_3_5 0 12
theorem lower_3_18 : LowerBound 3 18 1648558080 := from_3_5 0 13
end LeapsInBounds.Proofs.MapFoldingExtension
