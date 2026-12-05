/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut06
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut33
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut35
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut36
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut37
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut38
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree033

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0408 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 33) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 409) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_163 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (33 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_135 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (191 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0409 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 34) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 409) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_163 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (34 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_135 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (192 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 := by omega
  rcases hcases with h10 | h10 | h10
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h10 h10 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0410 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 35) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 409) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_161 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (35 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_133 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0411 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 409) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_126 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_159 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e2 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e3 : x 9 - x 0 ≤ (168 : ℤ) := by
    omega
  have e4 : x 4 - x 9 ≤ (-133 : ℤ) := by
    have hc := cut_166 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (32 : ℤ) ≤ x 4 ∧ x 4 ≤ (35 : ℤ) := by omega
  have hcases : x 4 = 32 ∨ x 4 = 33 ∨ x 4 = 34 ∨ x 4 = 35 := by omega
  rcases hcases with h4 | h4 | h4 | h4
  · exact node_0407 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0408 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0409 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0410 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28

theorem node_0412 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 170) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 409) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_661 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_142 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_719 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h10 h10 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0413 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 409) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-157 : ℤ) := by
    have hc := cut_157 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (173 : ℤ) := by
    have hc := cut_117 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (168 : ℤ) ≤ x 9 ∧ x 9 ≤ (173 : ℤ) := by omega
  have hcases : x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0411 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0412 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0414 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 188) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 411) (h21 : x 21 = 456) (h24 : x 24 = 544) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_747 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-188 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (544 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-178 : ℤ) := by
    have hc := cut_772 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (366 : ℤ) ≤ x 17 ∧ x 17 ≤ (366 : ℤ) := by omega
  have hcases : x 17 = 366 := by omega
  have h17 := hcases
  exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0415 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 411) (h21 : x 21 = 456) (h24 : x 24 = 544) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_663 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (544 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-177 : ℤ) := by
    have hc := cut_757 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_720 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (190 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 := by omega
  rcases hcases with h10 | h10 | h10
  · exact node_0414 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0416 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 188) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 411) (h21 : x 21 = 456) (h24 : x 24 = 545) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_747 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-188 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (545 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-178 : ℤ) := by
    have hc := cut_772 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (366 : ℤ) ≤ x 17 ∧ x 17 ≤ (367 : ℤ) := by omega
  have hcases : x 17 = 366 ∨ x 17 = 367 := by omega
  rcases hcases with h17 | h17
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0417 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 411) (h21 : x 21 = 456) (h24 : x 24 = 545) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_663 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (545 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-177 : ℤ) := by
    have hc := cut_757 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_720 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (191 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact node_0416 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0418 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 188) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 411) (h21 : x 21 = 456) (h24 : x 24 = 546) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_748 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-188 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (546 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-178 : ℤ) := by
    have hc := cut_773 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (366 : ℤ) ≤ x 17 ∧ x 17 ≤ (368 : ℤ) := by omega
  have hcases : x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 := by omega
  rcases hcases with h17 | h17 | h17
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0419 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 411) (h21 : x 21 = 456) (h24 : x 24 = 546) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_675 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (546 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-177 : ℤ) := by
    have hc := cut_759 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_721 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (192 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10
  · exact node_0418 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
