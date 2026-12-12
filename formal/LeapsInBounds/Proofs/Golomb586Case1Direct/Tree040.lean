/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut26
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut31
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut33
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut34
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut35
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut36
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut37
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut38
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree039

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0480 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_636 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (185 : ℤ) := by
    have hc := cut_028 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (196 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 ∨ x 10 = 196 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h10 h10 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_0481 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 550) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_637 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_356 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_700 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0482 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_346 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_356 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_700 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0483 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 412) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 19 - x 24 ≤ (-133 : ℤ) := by
    have hc := cut_444 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 19 ≤ (-412 : ℤ) := by
    omega
  have e2 : x 18 - x 0 ≤ (392 : ℤ) := by
    omega
  have e3 : x 24 - x 18 ≤ (160 : ℤ) := by
    have hc := cut_344 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (545 : ℤ) ≤ x 24 ∧ x 24 ≤ (552 : ℤ) := by omega
  have hcases : x 24 = 545 ∨ x 24 = 546 ∨ x 24 = 547 ∨ x 24 = 548 ∨ x 24 = 549 ∨ x 24 = 550 ∨ x 24 = 551 ∨ x 24 = 552 := by omega
  rcases hcases with h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24
  · exact node_0476 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0477 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0478 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0479 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0480 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0481 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h18 h24 h19 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0482 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28

theorem node_0484 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 546) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (92 : ℤ) := by
    have hc := cut_030 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-456 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (546 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-176 : ℤ) := by
    have hc := cut_759 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (364 : ℤ) ≤ x 17 ∧ x 17 ≤ (370 : ℤ) := by omega
  have hcases : x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0485 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 547) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_676 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (547 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-176 : ℤ) := by
    have hc := cut_761 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_722 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0486 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 548) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-156 : ℤ) := by
    have hc := cut_526 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_312 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (167 : ℤ) ≤ x 9 ∧ x 9 ≤ (176 : ℤ) := by omega
  have hcases : x 9 = 167 ∨ x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h3 h18 h9 h24 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h9 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_0487 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-156 : ℤ) := by
    have hc := cut_529 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_299 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (167 : ℤ) ≤ x 9 ∧ x 9 ≤ (176 : ℤ) := by omega
  have hcases : x 9 = 167 ∨ x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h9 h24 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h9 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_0488 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_637 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_356 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_700 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0489 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_346 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_356 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_700 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0490 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 413) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 19 - x 24 ≤ (-133 : ℤ) := by
    have hc := cut_444 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 19 ≤ (-413 : ℤ) := by
    omega
  have e2 : x 18 - x 0 ≤ (392 : ℤ) := by
    omega
  have e3 : x 24 - x 18 ≤ (160 : ℤ) := by
    have hc := cut_344 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (546 : ℤ) ≤ x 24 ∧ x 24 ≤ (552 : ℤ) := by omega
  have hcases : x 24 = 546 ∨ x 24 = 547 ∨ x 24 = 548 ∨ x 24 = 549 ∨ x 24 = 550 ∨ x 24 = 551 ∨ x 24 = 552 := by omega
  rcases hcases with h24 | h24 | h24 | h24 | h24 | h24 | h24
  · exact node_0484 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0485 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0486 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0487 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h18 h24 h19 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0488 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0489 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28

theorem node_0491 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 175) (h11 : x 11 = 216) (h18 : x 18 = 392) (h19 : x 19 = 414) (h21 : x 21 = 456) (h24 : x 24 = 547) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_694 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_293 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_735 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
