module
public import LeapsInBounds.Proofs.BandFourSix.Mix
public import LeapsInBounds.Proofs.BandFourSix.Stamps
public import LeapsInBounds.Proofs.BandTouch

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

theorem from_6_12 (seed : H 3 5 = 3950372) (c2_6 : H 1 5 = 876) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 6 12 1505521378944 := by
  apply lower_from_H 5 11 20910019152 1505521378944 _ (by decide)
  have b4 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b4
  have b5 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := H_disjoint_general 5 6 5 (by decide)
  rw [strip_7,H_transpose 5 1] at b7
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_6_13 (seed : H 3 5 = 3950372) (c2_6 : H 1 5 = 876) (c3_6 : H 2 5 = 112024) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 6 13 4485613262832 := by
  apply lower_from_H 5 12 57507862344 4485613262832 _ (by decide)
  have b5 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b5
  have b6 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b7
  have b8 := H_disjoint_general 5 6 5 (by decide)
  rw [strip_7,H_transpose 5 1] at b8
  have b9 := Mixed.H_mixed 5 3 9 1 (by decide)
  rw [strip_11,strip_3,H_transpose 5 3,H_transpose 5 2] at b9
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_6_14 (seed : H 3 5 = 3950372) (c2_6 : H 1 5 = 876) (c3_6 : H 2 5 = 112024) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 6 14 13479431686560 := by
  apply lower_from_H 5 13 160469424840 13479431686560 _ (by decide)
  have b5 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b5
  have b6 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b7
  have b8 := H_disjoint_general 5 6 5 (by decide)
  rw [strip_7,H_transpose 5 1] at b8
  have b9 := Mixed.H_mixed 5 3 9 1 (by decide)
  rw [strip_11,strip_3,H_transpose 5 3,H_transpose 5 2] at b9
  have b10 := Mixed.H_mixed 5 3 10 1 (by decide)
  rw [strip_12,strip_3,H_transpose 5 3,H_transpose 5 2] at b10
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_6_15 (seed : H 3 5 = 3950372) (c2_6 : H 1 5 = 876) (c3_6 : H 2 5 = 112024) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 6 15 41419924933680 := by
  apply lower_from_H 5 14 460221388152 41419924933680 _ (by decide)
  have b5 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b5
  have b6 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b7
  have b8 := H_disjoint_general 5 6 5 (by decide)
  rw [strip_7,H_transpose 5 1] at b8
  have b9 := Mixed.H_mixed 5 3 9 1 (by decide)
  rw [strip_11,strip_3,H_transpose 5 3,H_transpose 5 2] at b9
  have b10 := Mixed.H_mixed 5 3 10 1 (by decide)
  rw [strip_12,strip_3,H_transpose 5 3,H_transpose 5 2] at b10
  have b11 := Mixed.H_mixed 5 3 11 1 (by decide)
  rw [strip_13,strip_3,H_transpose 5 3,H_transpose 5 2] at b11
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
