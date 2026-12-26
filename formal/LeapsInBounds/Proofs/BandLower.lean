module
public import LeapsInBounds.Proofs.BandCount
public import LeapsInBounds.Proofs.MapFoldingTranspose

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.MapFoldingTranspose

theorem band_lower_from (m n p L S T : ℕ) (hn : 0<n)
    (hl : LowerBound (m+1) (n+1) L) (hs : StampLowerBound (p+2) S)
    (hnum : ((n+1)*(p+2))*T ≤ (n+p+1)*L*S) :
    LowerBound (m+1) (n+p+1) T := by
  have h1 : (n+p+1)*L*S ≤ (n+p+1)*count (m+1) (n+1)*count 1 (p+2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) hs
  have h2 := hnum.trans (h1.trans (count_boundary_band m n p hn))
  exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (Nat.succ_pos _) (by omega))

theorem transpose_lower {m n L : ℕ} (h : LowerBound m n L) : LowerBound n m L := by
  unfold LowerBound at *
  rwa [count_transpose n m]

end LeapsInBounds.Proofs.BoundaryBand
