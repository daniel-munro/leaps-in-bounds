/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut29
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut30
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut31
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut33
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut34
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut36
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut37
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut38
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree035

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0432 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 188) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 548) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_740 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-188 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (548 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-178 : ℤ) := by
    have hc := cut_771 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (366 : ℤ) ≤ x 17 ∧ x 17 ≤ (370 : ℤ) := by omega
  have hcases : x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h10 h24 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0433 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 548) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_635 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_591 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_698 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact node_0432 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0434 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 412) (h21 : x 21 = 456) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_587 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_592 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_699 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0435 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 412) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 19 - x 24 ≤ (-133 : ℤ) := by
    have hc := cut_617 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 19 ≤ (-412 : ℤ) := by
    omega
  have e2 : x 18 - x 0 ≤ (391 : ℤ) := by
    omega
  have e3 : x 24 - x 18 ≤ (158 : ℤ) := by
    have hc := cut_586 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (545 : ℤ) ≤ x 24 ∧ x 24 ≤ (549 : ℤ) := by omega
  have hcases : x 24 = 545 ∨ x 24 = 546 ∨ x 24 = 547 ∨ x 24 = 548 ∨ x 24 = 549 := by omega
  rcases hcases with h24 | h24 | h24 | h24 | h24
  · exact node_0427 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0429 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0431 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0433 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0434 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28

theorem node_0436 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 188) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 546) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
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

theorem node_0437 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 546) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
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
  · exact node_0436 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0438 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 188) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 547) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_749 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-188 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (547 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-178 : ℤ) := by
    have hc := cut_774 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (366 : ℤ) ≤ x 17 ∧ x 17 ≤ (369 : ℤ) := by omega
  have hcases : x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 := by omega
  rcases hcases with h17 | h17 | h17 | h17
  · exact clash h h2 h17 h10 h24 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)

theorem node_0439 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 547) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_676 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (547 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-177 : ℤ) := by
    have hc := cut_761 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_722 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact node_0438 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0440 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h10 : x 10 = 188) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 548) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_740 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-188 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (548 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-178 : ℤ) := by
    have hc := cut_771 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (366 : ℤ) ≤ x 17 ∧ x 17 ≤ (370 : ℤ) := by omega
  have hcases : x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h10 h24 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0441 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 413) (h21 : x 21 = 456) (h24 : x 24 = 548) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_635 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_591 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_698 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact node_0440 x h h0 h1 h2 h3 h7 h10 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0442 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 413) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 19 - x 24 ≤ (-133 : ℤ) := by
    have hc := cut_617 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 19 ≤ (-413 : ℤ) := by
    omega
  have e2 : x 18 - x 0 ≤ (391 : ℤ) := by
    omega
  have e3 : x 24 - x 18 ≤ (158 : ℤ) := by
    have hc := cut_586 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (546 : ℤ) ≤ x 24 ∧ x 24 ≤ (549 : ℤ) := by omega
  have hcases : x 24 = 546 ∨ x 24 = 547 ∨ x 24 = 548 ∨ x 24 = 549 := by omega
  rcases hcases with h24 | h24 | h24 | h24
  · exact node_0437 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0439 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0441 x h h0 h1 h2 h3 h7 h11 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h18 h24 h19 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0443 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 216) (h18 : x 18 = 391) (h19 : x 19 = 414) (h21 : x 21 = 456) (h24 : x 24 = 547) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_622 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 24 - x 0 ≤ (547 : ℤ) := by
    omega
  have e3 : x 17 - x 24 ≤ (-177 : ℤ) := by
    have hc := cut_768 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_734 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
