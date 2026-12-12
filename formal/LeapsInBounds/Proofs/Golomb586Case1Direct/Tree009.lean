/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut06
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut24
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut26
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut28
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree008

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0108 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 216) (h18 : x 18 = 393) (h19 : x 19 = 415) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_521 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (175 : ℤ) := by
    have hc := cut_323 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (175 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0107 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0109 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 216) (h18 : x 18 = 393) (h19 : x 19 = 416) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_484 x h
    rw [h0, h1, h2, h3, h7, h11, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_488 x h
    rw [h0, h1, h2, h3, h7, h11, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_577 x h
    rw [h0, h1, h2, h3, h7, h11, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0110 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 216) (h18 : x 18 = 393) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 28 - x 19 ≤ (176 : ℤ) := by
    have hc := cut_227 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 28 ≤ (-585 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 19 - x 25 ≤ (-155 : ℤ) := by
    have hc := cut_483 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (409 : ℤ) ≤ x 19 ∧ x 19 ≤ (416 : ℤ) := by omega
  have hcases : x 19 = 409 ∨ x 19 = 410 ∨ x 19 = 411 ∨ x 19 = 412 ∨ x 19 = 413 ∨ x 19 = 414 ∨ x 19 = 415 ∨ x 19 = 416 := by omega
  rcases hcases with h19 | h19 | h19 | h19 | h19 | h19 | h19 | h19
  · exact node_0096 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0098 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0100 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0102 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0104 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0106 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0108 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0109 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28

theorem node_0111 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 33) (h7 : x 7 = 133) (h9 : x 9 = 168) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 409) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_155 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (33 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_124 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (191 : ℤ) ≤ x 10 ∧ x 10 ≤ (191 : ℤ) := by omega
  have hcases : x 10 = 191 := by omega
  have h10 := hcases
  exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0112 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 34) (h7 : x 7 = 133) (h9 : x 9 = 168) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 409) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_155 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (34 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_124 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (191 : ℤ) ≤ x 10 ∧ x 10 ≤ (192 : ℤ) := by omega
  have hcases : x 10 = 191 ∨ x 10 = 192 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h10 h10 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0113 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 37) (h7 : x 7 = 133) (h9 : x 9 = 168) (h10 : x 10 = 195) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 409) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-175 : ℤ) := by
    have hc := cut_278 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h10, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-195 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_125 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h10, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (370 : ℤ) := by omega
  have hcases : x 17 = 370 := by omega
  have h17 := hcases
  exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0114 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 37) (h7 : x 7 = 133) (h9 : x 9 = 168) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 409) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_154 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (37 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_123 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (191 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h10 h10 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact node_0113 x h h0 h1 h2 h3 h4 h7 h9 h10 h11 h18 h19 h21 h25 h26 h27 h28

theorem node_0115 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h9 : x 9 = 168) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 409) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_122 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_153 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e2 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e3 : x 9 - x 0 ≤ (168 : ℤ) := by
    omega
  have e4 : x 4 - x 9 ≤ (-131 : ℤ) := by
    have hc := cut_165 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (33 : ℤ) ≤ x 4 ∧ x 4 ≤ (37 : ℤ) := by omega
  have hcases : x 4 = 33 ∨ x 4 = 34 ∨ x 4 = 35 ∨ x 4 = 36 ∨ x 4 = 37 := by omega
  rcases hcases with h4 | h4 | h4 | h4 | h4
  · exact node_0111 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0112 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h0 h7 h4 h9 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h7 h4 h9 (by decide) (by decide) (by decide) (by decide)
  · exact node_0114 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28

theorem node_0116 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 409) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-157 : ℤ) := by
    have hc := cut_152 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (173 : ℤ) := by
    have hc := cut_114 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (168 : ℤ) ≤ x 9 ∧ x 9 ≤ (173 : ℤ) := by omega
  have hcases : x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0115 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h19 h11 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0117 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 216) (h17 : x 17 = 363) (h18 : x 18 = 394) (h19 : x 19 = 410) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 2 - x 10 ≤ (-180 : ℤ) := by
    have hc := cut_098 x h
    rw [h0, h1, h2, h3, h7, h17, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 2 ≤ (-7 : ℤ) := by
    omega
  have e2 : x 17 - x 0 ≤ (363 : ℤ) := by
    omega
  have e3 : x 10 - x 17 ≤ (-175 : ℤ) := by
    have hc := cut_572 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (188 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0118 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 410) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (92 : ℤ) := by
    have hc := cut_076 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-455 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_229 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (363 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 363 ∨ x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact node_0117 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0119 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 216) (h17 : x 17 = 363) (h18 : x 18 = 394) (h19 : x 19 = 411) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 2 - x 10 ≤ (-180 : ℤ) := by
    have hc := cut_097 x h
    rw [h0, h1, h2, h3, h7, h17, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 2 ≤ (-7 : ℤ) := by
    omega
  have e2 : x 17 - x 0 ≤ (363 : ℤ) := by
    omega
  have e3 : x 10 - x 17 ≤ (-175 : ℤ) := by
    have hc := cut_571 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (188 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
