module
public import LeapsInBounds.Proofs.BandFourSix.Mix
public import LeapsInBounds.Proofs.BandFourSix.Stamps
public import LeapsInBounds.Proofs.BandOverlapMeanders

/-!
A linear optimizer identifies a short list of useful inequalities.
Lean derives the numerical bound from this list by integer arithmetic,
without trusting the optimizer or any approximation to its coefficients.
The decompositions use the two-ended constructions of Tessera868.
Developed with OpenAI Codex under laserbear's direction.
-/

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
open LeapsInBounds.Folding LeapsInBounds.Proofs LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Proofs.BandFourSix
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000

private theorem onLeft (m n k : ℕ) : H m n * k = k * H m n := Nat.mul_comm _ _

theorem from_4_18 (seed : H 3 5 = 3950372) (c4_5 : H 3 4 = 306996) : LowerBound 4 18 78440859154944 := by
  apply lower_from_H 3 17 1089456377152 78440859154944 _ (by decide)
  have b2 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b2
  have b3 := H_overlap_exactSeams 3 6 11 (by decide) (by decide) (by decide)
  rw [H_transpose 3 0,strip_4,strip_7,strip_13] at b3
  have b3 := b3.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ meander_upper_6) _)
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
