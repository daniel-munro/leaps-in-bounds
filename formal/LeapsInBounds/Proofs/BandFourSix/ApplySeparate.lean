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

theorem from_4_13 (seed : H 3 5 = 3950372) (c4_5 : H 3 4 = 306996) : LowerBound 4 13 325393470272 := by
  apply lower_from_H 3 12 6257566736 325393470272 _ (by decide)
  have b2 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b2
  have b3 := Mixed.H_mixed 3 5 2 1 (by decide)
  rw [strip_4,strip_3] at b3
  have b4 := Mixed.H_mixed 3 5 3 1 (by decide)
  rw [strip_5,strip_3] at b4
  have b5 := Mixed.H_mixed 3 5 4 1 (by decide)
  rw [strip_6,strip_3] at b5
  have b6 := Mixed.H_mixed 3 5 5 1 (by decide)
  rw [strip_7,strip_3] at b6
  have b7 := Mixed.H_mixed 3 5 6 1 (by decide)
  rw [strip_8,strip_3] at b7
  have b8 := Mixed.H_mixed 3 5 7 1 (by decide)
  rw [strip_9,strip_3] at b8
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_4_14 (seed : H 3 5 = 3950372) (c4_5 : H 3 4 = 306996) : LowerBound 4 14 963540690112 := by
  apply lower_from_H 3 13 17206083752 963540690112 _ (by decide)
  have b2 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b2
  have b3 := Mixed.H_mixed 3 5 2 1 (by decide)
  rw [strip_4,strip_3] at b3
  have b4 := Mixed.H_mixed 3 5 3 1 (by decide)
  rw [strip_5,strip_3] at b4
  have b5 := Mixed.H_mixed 3 5 4 1 (by decide)
  rw [strip_6,strip_3] at b5
  have b6 := Mixed.H_mixed 3 5 5 1 (by decide)
  rw [strip_7,strip_3] at b6
  have b7 := Mixed.H_mixed 3 5 6 1 (by decide)
  rw [strip_8,strip_3] at b7
  have b8 := Mixed.H_mixed 3 5 7 1 (by decide)
  rw [strip_9,strip_3] at b8
  have b9 := Mixed.H_mixed 3 5 8 1 (by decide)
  rw [strip_10,strip_3] at b9
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_4_15 (seed : H 3 5 = 3950372) (c4_5 : H 3 4 = 306996) : LowerBound 4 15 2907499638240 := by
  apply lower_from_H 3 14 48458327304 2907499638240 _ (by decide)
  have b2 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b2
  have b3 := Mixed.H_mixed 3 5 2 1 (by decide)
  rw [strip_4,strip_3] at b3
  have b4 := Mixed.H_mixed 3 5 3 1 (by decide)
  rw [strip_5,strip_3] at b4
  have b5 := Mixed.H_mixed 3 5 4 1 (by decide)
  rw [strip_6,strip_3] at b5
  have b6 := Mixed.H_mixed 3 5 5 1 (by decide)
  rw [strip_7,strip_3] at b6
  have b7 := Mixed.H_mixed 3 5 6 1 (by decide)
  rw [strip_8,strip_3] at b7
  have b8 := Mixed.H_mixed 3 5 7 1 (by decide)
  rw [strip_9,strip_3] at b8
  have b9 := Mixed.H_mixed 3 5 8 1 (by decide)
  rw [strip_10,strip_3] at b9
  have b10 := Mixed.H_mixed 3 5 9 1 (by decide)
  rw [strip_11,strip_3] at b10
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_4_16 (seed : H 3 5 = 3950372) (c4_5 : H 3 4 = 306996) : LowerBound 4 16 8807284342272 := by
  apply lower_from_H 3 15 137613817848 8807284342272 _ (by decide)
  have b2 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b2
  have b3 := Mixed.H_mixed 3 5 2 1 (by decide)
  rw [strip_4,strip_3] at b3
  have b4 := Mixed.H_mixed 3 5 3 1 (by decide)
  rw [strip_5,strip_3] at b4
  have b5 := Mixed.H_mixed 3 5 4 1 (by decide)
  rw [strip_6,strip_3] at b5
  have b6 := Mixed.H_mixed 3 5 5 1 (by decide)
  rw [strip_7,strip_3] at b6
  have b7 := Mixed.H_mixed 3 5 6 1 (by decide)
  rw [strip_8,strip_3] at b7
  have b8 := Mixed.H_mixed 3 5 7 1 (by decide)
  rw [strip_9,strip_3] at b8
  have b9 := Mixed.H_mixed 3 5 8 1 (by decide)
  rw [strip_10,strip_3] at b9
  have b10 := Mixed.H_mixed 3 5 9 1 (by decide)
  rw [strip_11,strip_3] at b10
  have b11 := Mixed.H_mixed 3 5 10 1 (by decide)
  rw [strip_12,strip_3] at b11
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_4_17 (seed : H 3 5 = 3950372) (c4_5 : H 3 4 = 306996) : LowerBound 4 17 27195569618848 := by
  apply lower_from_H 3 16 399934847336 27195569618848 _ (by decide)
  have b2 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b2
  have b3 := Mixed.H_mixed 3 5 2 1 (by decide)
  rw [strip_4,strip_3] at b3
  have b4 := Mixed.H_mixed 3 5 3 1 (by decide)
  rw [strip_5,strip_3] at b4
  have b5 := Mixed.H_mixed 3 5 4 1 (by decide)
  rw [strip_6,strip_3] at b5
  have b6 := Mixed.H_mixed 3 5 5 1 (by decide)
  rw [strip_7,strip_3] at b6
  have b7 := Mixed.H_mixed 3 5 6 1 (by decide)
  rw [strip_8,strip_3] at b7
  have b8 := Mixed.H_mixed 3 5 7 1 (by decide)
  rw [strip_9,strip_3] at b8
  have b9 := Mixed.H_mixed 3 5 8 1 (by decide)
  rw [strip_10,strip_3] at b9
  have b10 := Mixed.H_mixed 3 5 9 1 (by decide)
  rw [strip_11,strip_3] at b10
  have b11 := Mixed.H_mixed 3 5 10 1 (by decide)
  rw [strip_12,strip_3] at b11
  have b12 := Mixed.H_mixed 3 5 11 1 (by decide)
  rw [strip_13,strip_3] at b12
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_5_11 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 5 11 148812295775 := by
  apply lower_from_H 4 10 2705678105 148812295775 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 4 6 1 1 (by decide)
  rw [strip_3] at b5
  have b6 := Mixed.H_mixed 4 6 3 3 (by decide)
  rw [strip_5,H_transpose 4 3] at b6
  have b7 := Mixed.H_mixed 4 6 4 3 (by decide)
  rw [strip_6,strip_5,H_transpose 4 3] at b7
  have b8 := Mixed.H_mixed 4 5 5 1 (by decide)
  rw [strip_7,strip_3] at b8
  have b9 := Mixed.H_mixed 4 4 6 1 (by decide)
  rw [strip_8,strip_3,H_transpose 4 3] at b9
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_5_12 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 5 12 433022904180 := by
  apply lower_from_H 4 11 7217048403 433022904180 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 4 6 1 1 (by decide)
  rw [strip_3] at b5
  have b6 := Mixed.H_mixed 4 5 3 1 (by decide)
  rw [strip_5,strip_3] at b6
  have b7 := Mixed.H_mixed 4 6 3 3 (by decide)
  rw [strip_5,H_transpose 4 3] at b7
  have b8 := Mixed.H_mixed 4 6 4 3 (by decide)
  rw [strip_6,strip_5,H_transpose 4 3] at b8
  have b9 := Mixed.H_mixed 4 4 6 1 (by decide)
  rw [strip_8,strip_3,H_transpose 4 3] at b9
  have b10 := Mixed.H_mixed 4 6 5 3 (by decide)
  rw [strip_7,strip_5,H_transpose 4 3] at b10
  have b11 := Mixed.H_mixed 4 4 7 1 (by decide)
  rw [strip_9,strip_3,H_transpose 4 3] at b11
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_5_13 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 5 13 1262513714800 := by
  apply lower_from_H 4 12 19423287920 1262513714800 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 4 6 3 3 (by decide)
  rw [strip_5,H_transpose 4 3] at b5
  have b6 := Mixed.H_mixed 4 6 6 3 (by decide)
  rw [strip_8,strip_5,H_transpose 4 3] at b6
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_6_9 (seed : H 3 5 = 3950372) (c3_6 : H 2 5 = 112024) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 6 9 58202803692 := by
  apply lower_from_H 5 8 1077829698 58202803692 _ (by decide)
  have b4 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b4
  have b5 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 5 6 1 1 (by decide)
  rw [strip_3] at b7
  have b8 := Mixed.H_mixed 5 5 3 3 (by decide)
  rw [strip_5,H_transpose 5 2] at b8
  have b9 := Mixed.H_mixed 5 3 5 1 (by decide)
  rw [strip_7,strip_3,H_transpose 5 3,H_transpose 5 2] at b9
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_6_10 (seed : H 3 5 = 3950372) (c3_6 : H 2 5 = 112024) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 6 10 169689452460 := by
  apply lower_from_H 5 9 2828157541 169689452460 _ (by decide)
  have b4 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b4
  have b5 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 5 6 1 1 (by decide)
  rw [strip_3] at b7
  have b8 := Mixed.H_mixed 5 3 5 1 (by decide)
  rw [strip_7,strip_3,H_transpose 5 3,H_transpose 5 2] at b8
  have b9 := Mixed.H_mixed 5 5 4 3 (by decide)
  rw [strip_6,strip_5,H_transpose 5 2] at b9
  have b10 := Mixed.H_mixed 5 3 6 1 (by decide)
  rw [strip_8,strip_3,H_transpose 5 3,H_transpose 5 2] at b10
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_6_11 (seed : H 3 5 = 3950372) (c3_6 : H 2 5 = 112024) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 6 11 501120282960 := by
  apply lower_from_H 5 10 7592731560 501120282960 _ (by decide)
  have b4 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b4
  have b5 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 5 6 1 1 (by decide)
  rw [strip_3] at b7
  have b8 := Mixed.H_mixed 5 3 5 1 (by decide)
  rw [strip_7,strip_3,H_transpose 5 3,H_transpose 5 2] at b8
  have b9 := Mixed.H_mixed 5 3 6 1 (by decide)
  rw [strip_8,strip_3,H_transpose 5 3,H_transpose 5 2] at b9
  have b10 := Mixed.H_mixed 5 5 5 3 (by decide)
  rw [strip_7,strip_5,H_transpose 5 2] at b10
  have b11 := Mixed.H_mixed 5 3 7 1 (by decide)
  rw [strip_9,strip_3,H_transpose 5 3,H_transpose 5 2] at b11
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_7_8 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 7 8 66334535680 := by
  apply lower_from_H 6 7 1184545280 66334535680 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 3 1 (by decide)
  rw [strip_5,strip_3,H_transpose 6 3,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 4 1 (by decide)
  rw [strip_6,strip_3,H_transpose 6 3,H_transpose 6 2] at b7
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_7_9 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 7 9 201302615808 := by
  apply lower_from_H 6 8 3195279616 201302615808 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 3 1 (by decide)
  rw [strip_5,strip_3,H_transpose 6 3,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 4 1 (by decide)
  rw [strip_6,strip_3,H_transpose 6 3,H_transpose 6 2] at b7
  have b8 := Mixed.H_mixed 6 3 5 1 (by decide)
  rw [strip_7,strip_3,H_transpose 6 3,H_transpose 6 2] at b8
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_7_10 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 7 10 599808581120 := by
  apply lower_from_H 6 9 8568694016 599808581120 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 3 1 (by decide)
  rw [strip_5,strip_3,H_transpose 6 3,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 4 1 (by decide)
  rw [strip_6,strip_3,H_transpose 6 3,H_transpose 6 2] at b7
  have b8 := Mixed.H_mixed 6 3 5 1 (by decide)
  rw [strip_7,strip_3,H_transpose 6 3,H_transpose 6 2] at b8
  have b9 := Mixed.H_mixed 6 3 6 1 (by decide)
  rw [strip_8,strip_3,H_transpose 6 3,H_transpose 6 2] at b9
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_7_11 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 7 11 1805378043392 := by
  apply lower_from_H 6 10 23446468096 1805378043392 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 3 1 (by decide)
  rw [strip_5,strip_3,H_transpose 6 3,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 4 1 (by decide)
  rw [strip_6,strip_3,H_transpose 6 3,H_transpose 6 2] at b7
  have b8 := Mixed.H_mixed 6 3 5 1 (by decide)
  rw [strip_7,strip_3,H_transpose 6 3,H_transpose 6 2] at b8
  have b9 := Mixed.H_mixed 6 3 6 1 (by decide)
  rw [strip_8,strip_3,H_transpose 6 3,H_transpose 6 2] at b9
  have b10 := Mixed.H_mixed 6 3 7 1 (by decide)
  rw [strip_9,strip_3,H_transpose 6 3,H_transpose 6 2] at b10
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_7_12 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 7 12 5417434401792 := by
  apply lower_from_H 6 11 64493266688 5417434401792 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 3 1 (by decide)
  rw [strip_5,strip_3,H_transpose 6 3,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 4 1 (by decide)
  rw [strip_6,strip_3,H_transpose 6 3,H_transpose 6 2] at b7
  have b8 := Mixed.H_mixed 6 3 5 1 (by decide)
  rw [strip_7,strip_3,H_transpose 6 3,H_transpose 6 2] at b8
  have b9 := Mixed.H_mixed 6 3 6 1 (by decide)
  rw [strip_8,strip_3,H_transpose 6 3,H_transpose 6 2] at b9
  have b10 := Mixed.H_mixed 6 3 7 1 (by decide)
  rw [strip_9,strip_3,H_transpose 6 3,H_transpose 6 2] at b10
  have b11 := Mixed.H_mixed 6 3 8 1 (by decide)
  rw [strip_10,strip_3,H_transpose 6 3,H_transpose 6 2] at b11
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_7_13 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 7 13 16533551646976 := by
  apply lower_from_H 6 12 181687380736 16533551646976 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 3 1 (by decide)
  rw [strip_5,strip_3,H_transpose 6 3,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 4 1 (by decide)
  rw [strip_6,strip_3,H_transpose 6 3,H_transpose 6 2] at b7
  have b8 := Mixed.H_mixed 6 3 5 1 (by decide)
  rw [strip_7,strip_3,H_transpose 6 3,H_transpose 6 2] at b8
  have b9 := Mixed.H_mixed 6 3 6 1 (by decide)
  rw [strip_8,strip_3,H_transpose 6 3,H_transpose 6 2] at b9
  have b10 := Mixed.H_mixed 6 3 7 1 (by decide)
  rw [strip_9,strip_3,H_transpose 6 3,H_transpose 6 2] at b10
  have b11 := Mixed.H_mixed 6 3 8 1 (by decide)
  rw [strip_10,strip_3,H_transpose 6 3,H_transpose 6 2] at b11
  have b12 := Mixed.H_mixed 6 3 9 1 (by decide)
  rw [strip_11,strip_3,H_transpose 6 3,H_transpose 6 2] at b12
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_7_14 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 7 14 50574813022720 := by
  apply lower_from_H 6 13 516069520640 50574813022720 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 3 1 (by decide)
  rw [strip_5,strip_3,H_transpose 6 3,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 4 1 (by decide)
  rw [strip_6,strip_3,H_transpose 6 3,H_transpose 6 2] at b7
  have b8 := Mixed.H_mixed 6 3 5 1 (by decide)
  rw [strip_7,strip_3,H_transpose 6 3,H_transpose 6 2] at b8
  have b9 := Mixed.H_mixed 6 3 6 1 (by decide)
  rw [strip_8,strip_3,H_transpose 6 3,H_transpose 6 2] at b9
  have b10 := Mixed.H_mixed 6 3 7 1 (by decide)
  rw [strip_9,strip_3,H_transpose 6 3,H_transpose 6 2] at b10
  have b11 := Mixed.H_mixed 6 3 8 1 (by decide)
  rw [strip_10,strip_3,H_transpose 6 3,H_transpose 6 2] at b11
  have b12 := Mixed.H_mixed 6 3 9 1 (by decide)
  rw [strip_11,strip_3,H_transpose 6 3,H_transpose 6 2] at b12
  have b13 := Mixed.H_mixed 6 3 10 1 (by decide)
  rw [strip_12,strip_3,H_transpose 6 3,H_transpose 6 2] at b13
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_7_15 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 7 15 157503931549440 := by
  apply lower_from_H 6 14 1500037443328 157503931549440 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 3 1 (by decide)
  rw [strip_5,strip_3,H_transpose 6 3,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 4 1 (by decide)
  rw [strip_6,strip_3,H_transpose 6 3,H_transpose 6 2] at b7
  have b8 := Mixed.H_mixed 6 3 5 1 (by decide)
  rw [strip_7,strip_3,H_transpose 6 3,H_transpose 6 2] at b8
  have b9 := Mixed.H_mixed 6 3 6 1 (by decide)
  rw [strip_8,strip_3,H_transpose 6 3,H_transpose 6 2] at b9
  have b10 := Mixed.H_mixed 6 3 7 1 (by decide)
  rw [strip_9,strip_3,H_transpose 6 3,H_transpose 6 2] at b10
  have b11 := Mixed.H_mixed 6 3 8 1 (by decide)
  rw [strip_10,strip_3,H_transpose 6 3,H_transpose 6 2] at b11
  have b12 := Mixed.H_mixed 6 3 9 1 (by decide)
  rw [strip_11,strip_3,H_transpose 6 3,H_transpose 6 2] at b12
  have b13 := Mixed.H_mixed 6 3 10 1 (by decide)
  rw [strip_12,strip_3,H_transpose 6 3,H_transpose 6 2] at b13
  have b14 := Mixed.H_mixed 6 3 11 1 (by decide)
  rw [strip_13,strip_3,H_transpose 6 3,H_transpose 6 2] at b14
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_7_16 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 7 16 440817629364224 := by
  apply lower_from_H 6 15 3935871690752 440817629364224 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := Mixed.H_mixed 6 3 3 1 (by decide)
  rw [strip_5,strip_3,H_transpose 6 3,H_transpose 6 5,H_transpose 6 2] at b6
  have b7 := Mixed.H_mixed 6 3 4 1 (by decide)
  rw [strip_6,strip_3,H_transpose 6 3,H_transpose 6 2] at b7
  have b8 := Mixed.H_mixed 6 3 5 1 (by decide)
  rw [strip_7,strip_3,H_transpose 6 3,H_transpose 6 2] at b8
  have b9 := Mixed.H_mixed 6 3 6 1 (by decide)
  rw [strip_8,strip_3,H_transpose 6 3,H_transpose 6 2] at b9
  have b10 := Mixed.H_mixed 6 3 7 1 (by decide)
  rw [strip_9,strip_3,H_transpose 6 3,H_transpose 6 2] at b10
  have b11 := Mixed.H_mixed 6 3 8 1 (by decide)
  rw [strip_10,strip_3,H_transpose 6 3,H_transpose 6 2] at b11
  have b12 := Mixed.H_mixed 6 3 9 1 (by decide)
  rw [strip_11,strip_3,H_transpose 6 3,H_transpose 6 2] at b12
  have b13 := Mixed.H_mixed 6 3 10 1 (by decide)
  rw [strip_12,strip_3,H_transpose 6 3,H_transpose 6 2] at b13
  have b14 := Mixed.H_mixed 6 3 11 1 (by decide)
  rw [strip_13,strip_3,H_transpose 6 3,H_transpose 6 2] at b14
  have b15 := Mixed.H_mixed 6 14 1 1 (by decide)
  rw [strip_3] at b15
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
