/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut06
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut24
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut25
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut26
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut46
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut47
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree085

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_1032 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 173) (h11 : x 11 = 218) (h18 : x 18 = 395) (h19 : x 19 = 416) (h21 : x 21 = 456) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-178 : ℤ) := by
    have hc := cut_926 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_503 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_942 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_1033 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 218) (h18 : x 18 = 395) (h19 : x 19 = 416) (h21 : x 21 = 456) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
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
  · exact node_1032 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_1034 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 173) (h11 : x 11 = 218) (h18 : x 18 = 395) (h19 : x 19 = 416) (h21 : x 21 = 456) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-178 : ℤ) := by
    have hc := cut_926 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_503 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_942 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h24 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_1035 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 218) (h18 : x 18 = 395) (h19 : x 19 = 416) (h21 : x 21 = 456) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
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
  · exact node_1034 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_1036 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 173) (h11 : x 11 = 218) (h18 : x 18 = 395) (h19 : x 19 = 416) (h21 : x 21 = 456) (h24 : x 24 = 553) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-178 : ℤ) := by
    have hc := cut_923 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_475 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_938 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h24 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_1037 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 218) (h18 : x 18 = 395) (h19 : x 19 = 416) (h21 : x 21 = 456) (h24 : x 24 = 553) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-159 : ℤ) := by
    have hc := cut_533 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (175 : ℤ) := by
    have hc := cut_322 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (170 : ℤ) ≤ x 9 ∧ x 9 ≤ (175 : ℤ) := by omega
  have hcases : x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_1036 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_1038 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 218) (h18 : x 18 = 395) (h19 : x 19 = 416) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 19 - x 24 ≤ (-133 : ℤ) := by
    have hc := cut_520 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 19 ≤ (-416 : ℤ) := by
    omega
  have e2 : x 18 - x 0 ≤ (395 : ℤ) := by
    omega
  have e3 : x 24 - x 18 ≤ (158 : ℤ) := by
    have hc := cut_470 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (549 : ℤ) ≤ x 24 ∧ x 24 ≤ (553 : ℤ) := by omega
  have hcases : x 24 = 549 ∨ x 24 = 550 ∨ x 24 = 551 ∨ x 24 = 552 ∨ x 24 = 553 := by omega
  rcases hcases with h24 | h24 | h24 | h24 | h24
  · exact node_1031 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h18 h24 h19 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_1033 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_1035 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_1037 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28

theorem node_1039 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 218) (h18 : x 18 = 395) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 28 - x 19 ≤ (176 : ℤ) := by
    have hc := cut_232 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 28 ≤ (-585 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 19 - x 25 ≤ (-155 : ℤ) := by
    have hc := cut_494 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (409 : ℤ) ≤ x 19 ∧ x 19 ≤ (416 : ℤ) := by omega
  have hcases : x 19 = 409 ∨ x 19 = 410 ∨ x 19 = 411 ∨ x 19 = 412 ∨ x 19 = 413 ∨ x 19 = 414 ∨ x 19 = 415 ∨ x 19 = 416 := by omega
  rcases hcases with h19 | h19 | h19 | h19 | h19 | h19 | h19 | h19
  · exact clash h h18 h25 h19 h28 (by decide) (by decide) (by decide) (by decide)
  · exact node_1022 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1023 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1024 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1026 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1028 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1030 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1038 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28

theorem node_1040 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 32) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 218) (h16 : x 16 = 340) (h18 : x 18 = 396) (h19 : x 19 = 409) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_164 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (32 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_136 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (190 : ℤ) := by omega
  have hcases : x 10 = 190 := by omega
  have h10 := hcases
  exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_1041 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 33) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 218) (h16 : x 16 = 340) (h18 : x 18 = 396) (h19 : x 19 = 409) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_164 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (33 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_136 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (191 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_1042 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 35) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 218) (h16 : x 16 = 340) (h18 : x 18 = 396) (h19 : x 19 = 409) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_162 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (35 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_134 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact clash h h2 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h10 h10 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_1043 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 218) (h16 : x 16 = 340) (h18 : x 18 = 396) (h19 : x 19 = 409) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_127 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_160 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e2 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e3 : x 9 - x 0 ≤ (168 : ℤ) := by
    omega
  have e4 : x 4 - x 9 ≤ (-133 : ℤ) := by
    have hc := cut_167 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (32 : ℤ) ≤ x 4 ∧ x 4 ≤ (35 : ℤ) := by omega
  have hcases : x 4 = 32 ∨ x 4 = 33 ∨ x 4 = 34 ∨ x 4 = 35 := by omega
  rcases hcases with h4 | h4 | h4 | h4
  · exact node_1040 x h h0 h1 h2 h3 h4 h7 h9 h11 h16 h18 h19 h21 h25 h26 h27 h28
  · exact node_1041 x h h0 h1 h2 h3 h4 h7 h9 h11 h16 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h4 h18 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_1042 x h h0 h1 h2 h3 h4 h7 h9 h11 h16 h18 h19 h21 h25 h26 h27 h28

end LeapsInBounds.Proofs.Golomb586Case1Direct
