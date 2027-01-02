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

theorem from_5_14 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 5 14 3823149204000 := by
  apply lower_from_H 4 13 54616417200 3823149204000 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := H_overlap_exactSeams 4 6 7 (by decide) (by decide) (by decide)
  rw [H_transpose 4 0,strip_5,strip_7,strip_9] at b5
  have b5 := b5.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ meander_upper_2) _)
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_5_15 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 5 15 11427190068000 := by
  apply lower_from_H 4 14 152362534240 11427190068000 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := H_overlap_exactSeams 4 6 8 (by decide) (by decide) (by decide)
  rw [H_transpose 4 0,strip_5,strip_7,strip_10] at b5
  have b5 := b5.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ meander_upper_3) _)
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_5_16 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 5 16 36497674835200 := by
  apply lower_from_H 4 15 456220935440 36497674835200 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := H_overlap_exactSeams 4 6 9 (by decide) (by decide) (by decide)
  rw [H_transpose 4 0,strip_5,strip_7,strip_11] at b5
  have b5 := b5.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ meander_upper_4) _)
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_5_17 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 5 17 112357143484800 := by
  apply lower_from_H 4 16 1321848746880 112357143484800 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := H_overlap_exactSeams 4 6 10 (by decide) (by decide) (by decide)
  rw [H_transpose 4 0,strip_5,strip_7,strip_12] at b5
  have b5 := b5.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ meander_upper_5) _)
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_5_18 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 5 18 364545550670400 := by
  apply lower_from_H 4 17 4050506118560 364545550670400 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := H_overlap_exactSeams 4 6 11 (by decide) (by decide) (by decide)
  rw [H_transpose 4 0,strip_5,strip_7,strip_13] at b5
  have b5 := b5.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ meander_upper_6) _)
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_6_16 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 6 16 128068660340736 := by
  apply lower_from_H 5 15 1334048545216 128068660340736 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := H_overlap_exactSeams 5 6 9 (by decide) (by decide) (by decide)
  rw [H_transpose 5 0,strip_6,strip_7,strip_11] at b6
  have b6 := b6.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ meander_upper_4) _)
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_6_17 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 6 17 394256039408640 := by
  apply lower_from_H 5 16 3865255288320 394256039408640 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := H_overlap_exactSeams 5 6 10 (by decide) (by decide) (by decide)
  rw [H_transpose 5 0,strip_6,strip_7,strip_12] at b6
  have b6 := b6.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ meander_upper_5) _)
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

theorem from_6_18 (seed : H 3 5 = 3950372) (c3_7 : H 2 6 = 1027744) (c4_5 : H 3 4 = 306996) : LowerBound 6 18 1279173488288256 := by
  apply lower_from_H 5 17 11844198965632 1279173488288256 _ (by decide)
  have b3 := Mixed.H_mixed 3 5 1 1 (by decide)
  rw [strip_3] at b3
  have b4 := Mixed.H_mixed 6 3 1 1 (by decide)
  rw [strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 2] at b4
  have b5 := Mixed.H_mixed 6 3 2 1 (by decide)
  rw [strip_4,strip_3,H_transpose 6 3,H_transpose 6 4,H_transpose 6 5,H_transpose 6 2] at b5
  have b6 := H_overlap_exactSeams 5 6 11 (by decide) (by decide) (by decide)
  rw [H_transpose 5 0,strip_6,strip_7,strip_13] at b6
  have b6 := b6.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ meander_upper_6) _)
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, onLeft] at *
  omega

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
