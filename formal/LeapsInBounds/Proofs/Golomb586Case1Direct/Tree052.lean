/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut25
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut26
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut27
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut28
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut29

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0624 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h17 : x 17 = 363) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 479) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 2 - x 10 ≤ (-180 : ℤ) := by
    have hc := cut_101 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 2 ≤ (-7 : ℤ) := by
    omega
  have e2 : x 17 - x 0 ≤ (363 : ℤ) := by
    omega
  have e3 : x 10 - x 17 ≤ (-175 : ℤ) := by
    have hc := cut_579 x h
    rw [h0, h1, h2, h3, h7, h17, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (188 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0625 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 479) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (93 : ℤ) := by
    have hc := cut_084 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-86 : ℤ) := by
    have hc := cut_514 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (363 : ℤ) ≤ x 17 ∧ x 17 ≤ (370 : ℤ) := by omega
  have hcases : x 17 = 363 ∨ x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact node_0624 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h25 h26 h27 h28
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0626 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 480) (h24 : x 24 = 548) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (92 : ℤ) := by
    have hc := cut_091 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_508 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (364 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0627 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 175) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 480) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (93 : ℤ) := by
    have hc := cut_092 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_295 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (363 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 363 ∨ x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h17 h24 h18 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0628 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 480) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-157 : ℤ) := by
    have hc := cut_527 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_328 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (168 : ℤ) ≤ x 9 ∧ x 9 ≤ (176 : ℤ) := by omega
  have hcases : x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)
  · exact node_0627 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0629 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 175) (h11 : x 11 = 216) (h17 : x 17 = 363) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 480) (h24 : x 24 = 550) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 2 - x 10 ≤ (-180 : ℤ) := by
    have hc := cut_099 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 2 ≤ (-7 : ℤ) := by
    omega
  have e2 : x 17 - x 0 ≤ (363 : ℤ) := by
    omega
  have e3 : x 10 - x 17 ≤ (-175 : ℤ) := by
    have hc := cut_582 x h
    rw [h0, h1, h2, h3, h7, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (188 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h10 h9 h17 (by decide) (by decide) (by decide) (by decide)

theorem node_0630 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 175) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 480) (h24 : x 24 = 550) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (93 : ℤ) := by
    have hc := cut_080 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_297 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (363 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 363 ∨ x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact node_0629 x h h0 h1 h2 h3 h7 h9 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0631 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 480) (h24 : x 24 = 550) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-157 : ℤ) := by
    have hc := cut_530 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_331 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (168 : ℤ) ≤ x 9 ∧ x 9 ≤ (176 : ℤ) := by omega
  have hcases : x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)
  · exact node_0630 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0632 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 175) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 480) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (93 : ℤ) := by
    have hc := cut_081 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_284 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (363 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 363 ∨ x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h17 h24 h18 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0633 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 480) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-157 : ℤ) := by
    have hc := cut_530 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_300 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (168 : ℤ) ≤ x 9 ∧ x 9 ≤ (176 : ℤ) := by omega
  have hcases : x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h9 h24 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)
  · exact node_0632 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0634 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 175) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 480) (h24 : x 24 = 553) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_550 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_284 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_563 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h24 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h18 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0635 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 394) (h19 : x 19 = 414) (h21 : x 21 = 456) (h22 : x 22 = 480) (h24 : x 24 = 553) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-157 : ℤ) := by
    have hc := cut_479 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (175 : ℤ) := by
    have hc := cut_300 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (168 : ℤ) ≤ x 9 ∧ x 9 ≤ (175 : ℤ) := by omega
  have hcases : x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h9 h24 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)
  · exact node_0634 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h22 h24 h25 h26 h27 h28

end LeapsInBounds.Proofs.Golomb586Case1Direct
