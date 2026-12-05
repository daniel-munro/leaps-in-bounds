/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut00
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut25
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut26
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut41
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut44
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut45
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree059

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0720 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 412) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 18 - x 22 ≤ (-84 : ℤ) := by
    have hc := cut_434 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 18 ≤ (-395 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 22 - x 25 ≤ (-84 : ℤ) := by
    have hc := cut_440 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (479 : ℤ) ≤ x 22 ∧ x 22 ≤ (487 : ℤ) := by omega
  have hcases : x 22 = 479 ∨ x 22 = 480 ∨ x 22 = 481 ∨ x 22 = 482 ∨ x 22 = 483 ∨ x 22 = 484 ∨ x 22 = 485 ∨ x 22 = 486 ∨ x 22 = 487 := by omega
  rcases hcases with h22 | h22 | h22 | h22 | h22 | h22 | h22 | h22 | h22
  · exact clash h h7 h18 h11 h22 (by decide) (by decide) (by decide) (by decide)
  · exact node_0710 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0712 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0714 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h18 h22 h22 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0716 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0718 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0719 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h7 h22 h11 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0721 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 194) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 456) (h22 : x 22 = 480) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_888 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-194 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_438 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0722 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 456) (h22 : x 22 = 480) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_831 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_436 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_885 x h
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
  · exact node_0721 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0723 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 456) (h22 : x 22 = 481) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-156 : ℤ) := by
    have hc := cut_522 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_309 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (167 : ℤ) ≤ x 9 ∧ x 9 ≤ (176 : ℤ) := by omega
  have hcases : x 9 = 167 ∨ x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0724 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 456) (h22 : x 22 = 482) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-156 : ℤ) := by
    have hc := cut_522 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_309 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (167 : ℤ) ≤ x 9 ∧ x 9 ≤ (176 : ℤ) := by omega
  have hcases : x 9 = 167 ∨ x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0725 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 194) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 456) (h22 : x 22 = 484) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_888 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-194 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (194 : ℤ) := by
    omega
  have e3 : x 17 - x 10 ≤ (178 : ℤ) := by
    have hc := cut_019 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0726 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 456) (h22 : x 22 = 484) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_831 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (184 : ℤ) := by
    have hc := cut_049 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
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
  · exact node_0725 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0727 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 194) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 456) (h22 : x 22 = 485) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_888 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-194 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (194 : ℤ) := by
    omega
  have e3 : x 17 - x 10 ≤ (177 : ℤ) := by
    have hc := cut_021 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0728 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 456) (h22 : x 22 = 485) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_831 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (183 : ℤ) := by
    have hc := cut_053 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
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
  · exact node_0727 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h22 h25 h26 h27 h28

theorem node_0729 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 456) (h22 : x 22 = 486) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (90 : ℤ) := by
    have hc := cut_065 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_442 x h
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

theorem node_0730 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 18 - x 22 ≤ (-84 : ℤ) := by
    have hc := cut_434 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 18 ≤ (-395 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 22 - x 25 ≤ (-84 : ℤ) := by
    have hc := cut_440 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (479 : ℤ) ≤ x 22 ∧ x 22 ≤ (487 : ℤ) := by omega
  have hcases : x 22 = 479 ∨ x 22 = 480 ∨ x 22 = 481 ∨ x 22 = 482 ∨ x 22 = 483 ∨ x 22 = 484 ∨ x 22 = 485 ∨ x 22 = 486 ∨ x 22 = 487 := by omega
  rcases hcases with h22 | h22 | h22 | h22 | h22 | h22 | h22 | h22 | h22
  · exact clash h h7 h18 h11 h22 (by decide) (by decide) (by decide) (by decide)
  · exact node_0722 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0723 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0724 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h18 h22 h22 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0726 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0728 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact node_0729 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h7 h22 h11 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0731 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 194) (h11 : x 11 = 216) (h18 : x 18 = 395) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 480) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_900 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-194 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-86 : ℤ) := by
    have hc := cut_515 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (370 : ℤ) := by omega
  have hcases : x 17 = 370 := by omega
  have h17 := hcases
  exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
