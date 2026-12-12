/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut24
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut25
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut26
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut43
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut44
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut45
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut47

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0936 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 174) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 415) (h21 : x 21 = 456) (h24 : x 24 = 548) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_869 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (548 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-177 : ℤ) := by
    have hc := cut_945 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_904 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0937 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 174) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 415) (h21 : x 21 = 456) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_870 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_502 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_905 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0938 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 174) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 415) (h21 : x 21 = 456) (h24 : x 24 = 550) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_871 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_503 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_906 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h24 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0939 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 174) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 415) (h21 : x 21 = 456) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_871 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_503 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_906 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0940 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 174) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 415) (h21 : x 21 = 456) (h24 : x 24 = 553) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_864 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_475 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_893 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h24 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0941 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 174) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 415) (h21 : x 21 = 456) (h24 : x 24 = 554) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_473 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_475 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_893 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h24 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0942 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 174) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 415) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 19 - x 24 ≤ (-133 : ℤ) := by
    have hc := cut_520 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 19 ≤ (-415 : ℤ) := by
    omega
  have e2 : x 18 - x 0 ≤ (395 : ℤ) := by
    omega
  have e3 : x 24 - x 18 ≤ (159 : ℤ) := by
    have hc := cut_470 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (548 : ℤ) ≤ x 24 ∧ x 24 ≤ (554 : ℤ) := by omega
  have hcases : x 24 = 548 ∨ x 24 = 549 ∨ x 24 = 550 ∨ x 24 = 551 ∨ x 24 = 552 ∨ x 24 = 553 ∨ x 24 = 554 := by omega
  rcases hcases with h24 | h24 | h24 | h24 | h24 | h24 | h24
  · exact node_0936 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0937 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0938 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h18 h24 h19 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0939 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0940 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0941 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h24 h25 h26 h27 h28

theorem node_0943 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 415) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_523 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (175 : ℤ) := by
    have hc := cut_325 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (175 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0942 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0944 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 173) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 416) (h21 : x 21 = 456) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_497 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (184 : ℤ) := by
    have hc := cut_058 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h10 h10 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0945 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 416) (h21 : x 21 = 456) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-159 : ℤ) := by
    have hc := cut_529 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (175 : ℤ) := by
    have hc := cut_330 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (170 : ℤ) ≤ x 9 ∧ x 9 ≤ (175 : ℤ) := by omega
  have hcases : x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0944 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0946 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 173) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 416) (h21 : x 21 = 456) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_498 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_503 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_906 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h10 h10 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0947 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 416) (h21 : x 21 = 456) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-159 : ℤ) := by
    have hc := cut_532 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (175 : ℤ) := by
    have hc := cut_332 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (170 : ℤ) ≤ x 9 ∧ x 9 ≤ (175 : ℤ) := by omega
  have hcases : x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0946 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
