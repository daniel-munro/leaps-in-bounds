/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut30
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut39
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut40
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut41
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut44
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut45
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut46
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree083
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree085
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree086
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree087

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_1056 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 193) (h11 : x 11 = 218) (h18 : x 18 = 396) (h19 : x 19 = 412) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_891 x h
    rw [h0, h1, h2, h3, h7, h10, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-193 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_801 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h10 h17 h11 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_1057 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 218) (h18 : x 18 = 396) (h19 : x 19 = 412) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_835 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_801 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_891 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_1056 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_1058 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 218) (h18 : x 18 = 396) (h19 : x 19 = 413) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_819 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_311 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (176 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_1059 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 193) (h11 : x 11 = 218) (h18 : x 18 = 396) (h19 : x 19 = 414) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_902 x h
    rw [h0, h1, h2, h3, h7, h10, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-193 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_816 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h10 h17 h11 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_1060 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 218) (h18 : x 18 = 396) (h19 : x 19 = 414) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_815 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_816 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_902 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_1059 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_1061 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 218) (h18 : x 18 = 396) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 28 - x 19 ≤ (176 : ℤ) := by
    have hc := cut_232 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 28 ≤ (-585 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 19 - x 25 ≤ (-157 : ℤ) := by
    have hc := cut_814 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (409 : ℤ) ≤ x 19 ∧ x 19 ≤ (414 : ℤ) := by omega
  have hcases : x 19 = 409 ∨ x 19 = 410 ∨ x 19 = 411 ∨ x 19 = 412 ∨ x 19 = 413 ∨ x 19 = 414 := by omega
  rcases hcases with h19 | h19 | h19 | h19 | h19 | h19
  · exact node_1054 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h18 h25 h19 h28 (by decide) (by decide) (by decide) (by decide)
  · exact node_1055 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1057 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1058 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_1060 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h25 h26 h27 h28

theorem node_1062 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 218) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-175 : ℤ) := by
    have hc := cut_612 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-218 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-175 : ℤ) := by
    have hc := cut_799 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (393 : ℤ) ≤ x 18 ∧ x 18 ≤ (396 : ℤ) := by omega
  have hcases : x 18 = 393 ∨ x 18 = 394 ∨ x 18 = 395 ∨ x 18 = 396 := by omega
  rcases hcases with h18 | h18 | h18 | h18
  · exact node_1003 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_1020 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_1039 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_1061 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28

theorem node_1063 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 219) (h18 : x 18 = 394) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-178 : ℤ) := by
    have hc := cut_918 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_614 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_931 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_1064 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 193) (h11 : x 11 = 219) (h18 : x 18 = 396) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_931 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-193 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_800 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (371 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17
  · exact clash h h2 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_1065 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 219) (h18 : x 18 = 396) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-178 : ℤ) := by
    have hc := cut_918 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_800 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_931 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_1064 x h h0 h1 h2 h3 h7 h10 h11 h18 h21 h25 h26 h27 h28
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_1066 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 219) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-175 : ℤ) := by
    have hc := cut_612 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-219 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-175 : ℤ) := by
    have hc := cut_799 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (394 : ℤ) ≤ x 18 ∧ x 18 ≤ (396 : ℤ) := by omega
  have hcases : x 18 = 394 ∨ x 18 = 395 ∨ x 18 = 396 := by omega
  rcases hcases with h18 | h18 | h18
  · exact node_1063 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact clash h h11 h18 h18 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_1065 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28

theorem node_1067 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 220) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-175 : ℤ) := by
    have hc := cut_612 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-220 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-175 : ℤ) := by
    have hc := cut_799 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (395 : ℤ) ≤ x 18 ∧ x 18 ≤ (396 : ℤ) := by omega
  have hcases : x 18 = 395 ∨ x 18 = 396 := by omega
  rcases hcases with h18 | h18
  · have hc := cut_915 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  · have hc := cut_915 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega

end LeapsInBounds.Proofs.Golomb586Case1Direct
