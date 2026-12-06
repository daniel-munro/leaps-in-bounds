/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut41
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut44
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree055
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree056
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree057

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0696 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 18 - x 22 ≤ (-84 : ℤ) := by
    have hc := cut_238 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 18 ≤ (-395 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 22 - x 25 ≤ (-84 : ℤ) := by
    have hc := cut_240 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (479 : ℤ) ≤ x 22 ∧ x 22 ≤ (487 : ℤ) := by omega
  have hcases : x 22 = 479 ∨ x 22 = 480 ∨ x 22 = 481 ∨ x 22 = 482 ∨ x 22 = 483 ∨ x 22 = 484 ∨ x 22 = 485 ∨ x 22 = 486 ∨ x 22 = 487 := by omega
  rcases hcases with h22 | h22 | h22 | h22 | h22 | h22 | h22 | h22 | h22
  · exact clash h h7 h18 h11 h22 (by decide) (by decide) (by decide) (by decide)
  · exact node_0671 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0681 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0692 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h18 h22 h22 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0693 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0694 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0695 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h7 h22 h11 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0697 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 194) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h22 : x 22 = 480) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_889 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-194 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_439 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0698 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h22 : x 22 = 480) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_832 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_437 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_886 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0697 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0699 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 194) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h22 : x 22 = 481) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_889 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-194 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_427 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0700 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h22 : x 22 = 481) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_832 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (185 : ℤ) := by
    have hc := cut_052 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (196 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 ∨ x 10 = 196 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0699 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0701 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 194) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h22 : x 22 = 482) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_889 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-194 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_427 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0702 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h22 : x 22 = 482) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_832 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (185 : ℤ) := by
    have hc := cut_050 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (196 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 ∨ x 10 = 196 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0701 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0703 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 194) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h22 : x 22 = 484) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_889 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-194 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (194 : ℤ) := by
    omega
  have e3 : x 17 - x 10 ≤ (178 : ℤ) := by
    have hc := cut_020 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0704 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h22 : x 22 = 484) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_832 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (184 : ℤ) := by
    have hc := cut_050 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0703 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0705 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 194) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h22 : x 22 = 485) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_889 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-194 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (194 : ℤ) := by
    omega
  have e3 : x 17 - x 10 ≤ (177 : ℤ) := by
    have hc := cut_022 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0706 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h22 : x 22 = 485) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_832 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (183 : ℤ) := by
    have hc := cut_054 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0705 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h22 h25 h26 h27 h28

theorem node_0707 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h22 : x 22 = 486) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (90 : ℤ) := by
    have hc := cut_066 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_443 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (366 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
