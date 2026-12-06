/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut24
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut25
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut30
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut39
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut46
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree001
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree003
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree028
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree089
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree090
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree091

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_1104 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 218) (h18 : x 18 = 395) (h19 : x 19 = 414) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_495 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_500 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_939 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (191 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_1103 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_1105 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 218) (h18 : x 18 = 395) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 28 - x 19 ≤ (175 : ℤ) := by
    have hc := cut_232 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 28 ≤ (-585 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 19 - x 25 ≤ (-157 : ℤ) := by
    have hc := cut_494 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (410 : ℤ) ≤ x 19 ∧ x 19 ≤ (414 : ℤ) := by omega
  have hcases : x 19 = 410 ∨ x 19 = 411 ∨ x 19 = 412 ∨ x 19 = 413 ∨ x 19 = 414 := by omega
  rcases hcases with h19 | h19 | h19 | h19 | h19
  · exact node_1097 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1098 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1100 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1102 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1104 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28

theorem node_1106 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 218) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-176 : ℤ) := by
    have hc := cut_612 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-218 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-176 : ℤ) := by
    have hc := cut_799 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (394 : ℤ) ≤ x 18 ∧ x 18 ≤ (395 : ℤ) := by omega
  have hcases : x 18 = 394 ∨ x 18 = 395 := by omega
  rcases hcases with h18 | h18
  · exact node_1096 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_1105 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28

theorem node_1107 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 219) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-176 : ℤ) := by
    have hc := cut_612 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-219 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-176 : ℤ) := by
    have hc := cut_799 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (395 : ℤ) ≤ x 18 ∧ x 18 ≤ (395 : ℤ) := by omega
  have hcases : x 18 = 395 := by omega
  have h18 := hcases
  exact clash h h11 h18 h18 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_1108 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 11 ≤ (-84 : ℤ) := by
    have hc := cut_422 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-176 : ℤ) := by
    have hc := cut_799 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 11 - x 18 ≤ (-176 : ℤ) := by
    have hc := cut_612 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (217 : ℤ) ≤ x 11 ∧ x 11 ≤ (219 : ℤ) := by omega
  have hcases : x 11 = 217 ∨ x 11 = 218 ∨ x 11 = 219 := by omega
  rcases hcases with h11 | h11 | h11
  · exact node_1087 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · exact node_1106 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · exact node_1107 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28

theorem node_1109 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 1 - x 7 ≤ (-130 : ℤ) := by
    have hc := cut_386 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 1 ≤ (-1 : ℤ) := by
    omega
  have e2 : x 7 - x 0 ≤ (134 : ℤ) := by
    have hc := cut_382 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (131 : ℤ) ≤ x 7 ∧ x 7 ≤ (134 : ℤ) := by omega
  have hcases : x 7 = 131 ∨ x 7 = 132 ∨ x 7 = 133 ∨ x 7 = 134 := by omega
  rcases hcases with h7 | h7 | h7 | h7
  · exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_1069 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact node_1108 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact clash h h2 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_1110 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 26 - x 21 ≤ (132 : ℤ) := by
    have hc := cut_381 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 26 ≤ (-580 : ℤ) := by
    omega
  have e2 : x 27 - x 0 ≤ (583 : ℤ) := by
    omega
  have e3 : x 21 - x 27 ≤ (-125 : ℤ) := by
    have hc := cut_383 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28] at hc
    omega
  have hrange : (448 : ℤ) ≤ x 21 ∧ x 21 ≤ (458 : ℤ) := by omega
  have hcases : x 21 = 448 ∨ x 21 = 449 ∨ x 21 = 450 ∨ x 21 = 451 ∨ x 21 = 452 ∨ x 21 = 453 ∨ x 21 = 454 ∨ x 21 = 455 ∨ x 21 = 456 ∨ x 21 = 457 ∨ x 21 = 458 := by omega
  rcases hcases with h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21
  · have hc := cut_376 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  · have hc := cut_376 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  · exact node_0014 x h h0 h1 h2 h3 h21 h25 h26 h27 h28
  · exact node_0015 x h h0 h1 h2 h3 h21 h25 h26 h27 h28
  · exact node_0016 x h h0 h1 h2 h3 h21 h25 h26 h27 h28
  · exact node_0017 x h h0 h1 h2 h3 h21 h25 h26 h27 h28
  · exact node_0043 x h h0 h1 h2 h3 h21 h25 h26 h27 h28
  · exact node_0347 x h h0 h1 h2 h3 h21 h25 h26 h27 h28
  · exact node_1109 x h h0 h1 h2 h3 h21 h25 h26 h27 h28
  · have hc := cut_385 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  · have hc := cut_385 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega

end LeapsInBounds.Proofs.Golomb586Case1Direct
