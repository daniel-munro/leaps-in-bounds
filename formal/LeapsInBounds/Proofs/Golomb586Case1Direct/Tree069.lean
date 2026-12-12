/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut29
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut31
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut34
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut35
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut36
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut38
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree067
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree068

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0828 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 392) (h19 : x 19 = 414) (h21 : x 21 = 456) (h24 : x 24 = 548) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_624 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (548 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-177 : ℤ) := by
    have hc := cut_770 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_736 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0829 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 392) (h19 : x 19 = 414) (h21 : x 21 = 456) (h24 : x 24 = 550) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_588 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_590 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_700 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0830 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 392) (h19 : x 19 = 414) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 19 - x 24 ≤ (-133 : ℤ) := by
    have hc := cut_628 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 19 ≤ (-414 : ℤ) := by
    omega
  have e2 : x 18 - x 0 ≤ (392 : ℤ) := by
    omega
  have e3 : x 24 - x 18 ≤ (158 : ℤ) := by
    have hc := cut_586 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (547 : ℤ) ≤ x 24 ∧ x 24 ≤ (550 : ℤ) := by omega
  have hcases : x 24 = 547 ∨ x 24 = 548 ∨ x 24 = 549 ∨ x 24 = 550 := by omega
  rcases hcases with h24 | h24 | h24 | h24
  · exact node_0827 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0828 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h18 h24 h19 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0829 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28

theorem node_0831 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 392) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 28 - x 19 ≤ (176 : ℤ) := by
    have hc := cut_232 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 28 ≤ (-585 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 19 - x 25 ≤ (-157 : ℤ) := by
    have hc := cut_621 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (409 : ℤ) ≤ x 19 ∧ x 19 ≤ (414 : ℤ) := by omega
  have hcases : x 19 = 409 ∨ x 19 = 410 ∨ x 19 = 411 ∨ x 19 = 412 ∨ x 19 = 413 ∨ x 19 = 414 := by omega
  rcases hcases with h19 | h19 | h19 | h19 | h19 | h19
  · exact node_0806 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h11 h19 h18 h28 (by decide) (by decide) (by decide) (by decide)
  · exact node_0814 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0821 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0826 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0830 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28

theorem node_0832 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 31) (h7 : x 7 = 132) (h9 : x 9 = 166) (h11 : x 11 = 217) (h18 : x 18 = 393) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_259 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (31 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_221 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (189 : ℤ) := by omega
  have hcases : x 10 = 189 := by omega
  have h10 := hcases
  exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0833 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 32) (h7 : x 7 = 132) (h9 : x 9 = 166) (h11 : x 11 = 217) (h18 : x 18 = 393) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_257 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (32 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_219 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (190 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0834 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 33) (h7 : x 7 = 132) (h9 : x 9 = 166) (h11 : x 11 = 217) (h18 : x 18 = 393) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_257 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (33 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_219 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (191 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 := by omega
  rcases hcases with h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0835 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 166) (h11 : x 11 = 217) (h18 : x 18 = 393) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_213 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_254 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e2 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e3 : x 9 - x 0 ≤ (166 : ℤ) := by
    omega
  have e4 : x 4 - x 9 ≤ (-133 : ℤ) := by
    have hc := cut_268 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (31 : ℤ) ≤ x 4 ∧ x 4 ≤ (33 : ℤ) := by omega
  have hcases : x 4 = 31 ∨ x 4 = 32 ∨ x 4 = 33 := by omega
  rcases hcases with h4 | h4 | h4
  · exact node_0832 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0833 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0834 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28

theorem node_0836 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 29) (h7 : x 7 = 132) (h9 : x 9 = 167) (h11 : x 11 = 217) (h18 : x 18 = 393) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_685 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (29 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (159 : ℤ) := by
    have hc := cut_223 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (188 : ℤ) := by omega
  have hcases : x 10 = 188 := by omega
  have h10 := hcases
  exact clash h h0 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0837 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 31) (h7 : x 7 = 132) (h9 : x 9 = 167) (h11 : x 11 = 217) (h18 : x 18 = 393) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_684 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (31 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (159 : ℤ) := by
    have hc := cut_221 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (190 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 := by omega
  rcases hcases with h10 | h10 | h10
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0838 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 32) (h7 : x 7 = 132) (h9 : x 9 = 167) (h11 : x 11 = 217) (h18 : x 18 = 393) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_683 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (32 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (159 : ℤ) := by
    have hc := cut_219 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (191 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0839 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 33) (h7 : x 7 = 132) (h9 : x 9 = 167) (h11 : x 11 = 217) (h18 : x 18 = 393) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_683 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (33 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (159 : ℤ) := by
    have hc := cut_219 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (192 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h10 h10 h11 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
