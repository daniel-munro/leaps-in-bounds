module
public import LeapsInBounds.Proofs.BandFourSix.Mix
public import LeapsInBounds.Proofs.BandFourSix.Stamps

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

theorem from_3_16 (seed : H 2 6 = 1027744) (c3_6 : H 2 5 = 112024) : LowerBound 3 16 562178201088 := by
  apply lower_from_H 2 15 11712045856 562178201088 _ (by decide)
  have b2 := Mixed.H_mixed 2 6 1 1 (by decide)
  rw [strip_3] at b2
  have b3 := Mixed.H_mixed 2 6 2 1 (by decide)
  rw [strip_4,strip_3] at b3
  have b4 := Mixed.H_mixed 2 6 3 1 (by decide)
  rw [strip_5,strip_3] at b4
  have b5 := Mixed.H_mixed 2 6 4 1 (by decide)
  rw [strip_6,strip_3] at b5
  have b6 := Mixed.H_mixed 2 6 5 1 (by decide)
  rw [strip_7,strip_3] at b6
  have b7 := Mixed.H_mixed 2 6 6 1 (by decide)
  rw [strip_8,strip_3] at b7
  have b8 := Mixed.H_mixed 2 6 7 1 (by decide)
  rw [strip_9,strip_3] at b8
  have b9 := Mixed.H_mixed 2 6 8 1 (by decide)
  rw [strip_10,strip_3] at b9
  have b10 := Mixed.H_mixed 2 6 9 1 (by decide)
  rw [strip_11,strip_3] at b10
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_3_17 (seed : H 2 6 = 1027744) (c3_6 : H 2 5 = 112024) : LowerBound 3 17 1694606351520 := by
  apply lower_from_H 2 16 33227575520 1694606351520 _ (by decide)
  have b2 := Mixed.H_mixed 2 6 1 1 (by decide)
  rw [strip_3] at b2
  have b3 := Mixed.H_mixed 2 6 2 1 (by decide)
  rw [strip_4,strip_3] at b3
  have b4 := Mixed.H_mixed 2 6 3 1 (by decide)
  rw [strip_5,strip_3] at b4
  have b5 := Mixed.H_mixed 2 6 4 1 (by decide)
  rw [strip_6,strip_3] at b5
  have b6 := Mixed.H_mixed 2 6 5 1 (by decide)
  rw [strip_7,strip_3] at b6
  have b7 := Mixed.H_mixed 2 6 6 1 (by decide)
  rw [strip_8,strip_3] at b7
  have b8 := Mixed.H_mixed 2 6 7 1 (by decide)
  rw [strip_9,strip_3] at b8
  have b9 := Mixed.H_mixed 2 6 8 1 (by decide)
  rw [strip_10,strip_3] at b9
  have b10 := Mixed.H_mixed 2 6 9 1 (by decide)
  rw [strip_11,strip_3] at b10
  have b11 := Mixed.H_mixed 2 6 10 1 (by decide)
  rw [strip_12,strip_3] at b11
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_3_18 (seed : H 2 6 = 1027744) (c3_6 : H 2 5 = 112024) : LowerBound 3 18 5210767806912 := by
  apply lower_from_H 2 17 96495700128 5210767806912 _ (by decide)
  have b2 := Mixed.H_mixed 2 6 1 1 (by decide)
  rw [strip_3] at b2
  have b3 := Mixed.H_mixed 2 6 2 1 (by decide)
  rw [strip_4,strip_3] at b3
  have b4 := Mixed.H_mixed 2 6 3 1 (by decide)
  rw [strip_5,strip_3] at b4
  have b5 := Mixed.H_mixed 2 6 4 1 (by decide)
  rw [strip_6,strip_3] at b5
  have b6 := Mixed.H_mixed 2 6 5 1 (by decide)
  rw [strip_7,strip_3] at b6
  have b7 := Mixed.H_mixed 2 6 6 1 (by decide)
  rw [strip_8,strip_3] at b7
  have b8 := Mixed.H_mixed 2 6 7 1 (by decide)
  rw [strip_9,strip_3] at b8
  have b9 := Mixed.H_mixed 2 6 8 1 (by decide)
  rw [strip_10,strip_3] at b9
  have b10 := Mixed.H_mixed 2 6 9 1 (by decide)
  rw [strip_11,strip_3] at b10
  have b11 := Mixed.H_mixed 2 6 10 1 (by decide)
  rw [strip_12,strip_3] at b11
  have b12 := Mixed.H_mixed 2 6 11 1 (by decide)
  rw [strip_13,strip_3] at b12
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
