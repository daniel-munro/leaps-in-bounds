/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut28
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut37
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree043

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0528 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 393) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-155 : ℤ) := by
    have hc := cut_251 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (175 : ℤ) := by
    have hc := cut_117 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (166 : ℤ) ≤ x 9 ∧ x 9 ≤ (175 : ℤ) := by omega
  have hcases : x 9 = 166 ∨ x 9 = 167 ∨ x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0520 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0526 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0527 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0529 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h17 : x 17 = 363) (h18 : x 18 = 393) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 2 - x 10 ≤ (-180 : ℤ) := by
    have hc := cut_100 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 2 ≤ (-7 : ℤ) := by
    omega
  have e2 : x 17 - x 0 ≤ (363 : ℤ) := by
    omega
  have e3 : x 10 - x 17 ≤ (-175 : ℤ) := by
    have hc := cut_573 x h
    rw [h0, h1, h2, h3, h7, h17, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (188 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_0530 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 393) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (93 : ℤ) := by
    have hc := cut_082 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_429 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (363 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 363 ∨ x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact node_0529 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0531 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 393) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 545) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (91 : ℤ) := by
    have hc := cut_094 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (545 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-175 : ℤ) := by
    have hc := cut_753 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (365 : ℤ) ≤ x 17 ∧ x 17 ≤ (370 : ℤ) := by omega
  have hcases : x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0532 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 393) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 546) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (92 : ℤ) := by
    have hc := cut_095 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (546 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-175 : ℤ) := by
    have hc := cut_754 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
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

theorem node_0533 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 393) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 547) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (92 : ℤ) := by
    have hc := cut_095 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_431 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (364 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0534 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h17 : x 17 = 363) (h18 : x 18 = 393) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 548) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 2 - x 10 ≤ (-180 : ℤ) := by
    have hc := cut_103 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 2 ≤ (-7 : ℤ) := by
    omega
  have e2 : x 17 - x 0 ≤ (363 : ℤ) := by
    omega
  have e3 : x 10 - x 17 ≤ (-175 : ℤ) := by
    have hc := cut_574 x h
    rw [h0, h1, h2, h3, h7, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (188 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_0535 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 393) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 548) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (93 : ℤ) := by
    have hc := cut_096 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_432 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (363 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 363 ∨ x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact node_0534 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0536 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 393) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (93 : ℤ) := by
    have hc := cut_086 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_433 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (363 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 363 ∨ x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h17 h21 h21 h24 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0537 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 393) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 550) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (93 : ℤ) := by
    have hc := cut_087 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_356 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (363 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 363 ∨ x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h17 h24 h18 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0538 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h17 : x 17 = 363) (h18 : x 18 = 393) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 2 - x 10 ≤ (-180 : ℤ) := by
    have hc := cut_102 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 2 ≤ (-7 : ℤ) := by
    omega
  have e2 : x 17 - x 0 ≤ (363 : ℤ) := by
    omega
  have e3 : x 10 - x 17 ≤ (-175 : ℤ) := by
    have hc := cut_566 x h
    rw [h0, h1, h2, h3, h7, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (188 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_0539 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 393) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (93 : ℤ) := by
    have hc := cut_087 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_356 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (363 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 363 ∨ x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact node_0538 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
