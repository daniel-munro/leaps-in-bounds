/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut00
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut30
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut39
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut41
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut43
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut45
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut46
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree026
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree027

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0336 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 218) (h18 : x 18 = 395) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_917 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (183 : ℤ) := by
    have hc := cut_071 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_0335 x h h0 h1 h2 h3 h7 h10 h11 h18 h21 h25 h26 h27 h28
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0337 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h10 : x 10 = 192) (h11 : x 11 = 218) (h18 : x 18 = 396) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_876 x h
    rw [h0, h1, h2, h3, h7, h10, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-192 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_794 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (369 : ℤ) ≤ x 17 ∧ x 17 ≤ (370 : ℤ) := by omega
  have hcases : x 17 = 369 ∨ x 17 = 370 := by omega
  rcases hcases with h17 | h17
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h10 h17 h11 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_0338 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 218) (h18 : x 18 = 396) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_825 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_794 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_876 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_0337 x h h0 h1 h2 h3 h7 h10 h11 h18 h21 h25 h26 h27 h28
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0339 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 218) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-175 : ℤ) := by
    have hc := cut_603 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-218 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-175 : ℤ) := by
    have hc := cut_788 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (393 : ℤ) ≤ x 18 ∧ x 18 ≤ (396 : ℤ) := by omega
  have hcases : x 18 = 393 ∨ x 18 = 394 ∨ x 18 = 395 ∨ x 18 = 396 := by omega
  rcases hcases with h18 | h18 | h18 | h18
  · exact node_0332 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_0334 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_0336 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_0338 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28

theorem node_0340 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 219) (h18 : x 18 = 394) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-178 : ℤ) := by
    have hc := cut_917 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_605 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_930 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0341 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h10 : x 10 = 192) (h11 : x 11 = 219) (h18 : x 18 = 396) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_930 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-192 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_790 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (370 : ℤ) ≤ x 17 ∧ x 17 ≤ (371 : ℤ) := by omega
  have hcases : x 17 = 370 ∨ x 17 = 371 := by omega
  rcases hcases with h17 | h17
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0342 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 219) (h18 : x 18 = 396) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-178 : ℤ) := by
    have hc := cut_917 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_790 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_930 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_0341 x h h0 h1 h2 h3 h7 h10 h11 h18 h21 h25 h26 h27 h28
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0343 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 219) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-175 : ℤ) := by
    have hc := cut_603 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-219 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-175 : ℤ) := by
    have hc := cut_788 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (394 : ℤ) ≤ x 18 ∧ x 18 ≤ (396 : ℤ) := by omega
  have hcases : x 18 = 394 ∨ x 18 = 395 ∨ x 18 = 396 := by omega
  rcases hcases with h18 | h18 | h18
  · exact node_0340 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact clash h h11 h18 h18 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0342 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28

theorem node_0344 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 220) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-175 : ℤ) := by
    have hc := cut_603 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-220 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-175 : ℤ) := by
    have hc := cut_788 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (395 : ℤ) ≤ x 18 ∧ x 18 ≤ (396 : ℤ) := by omega
  have hcases : x 18 = 395 ∨ x 18 = 396 := by omega
  rcases hcases with h18 | h18
  · have hc := cut_913 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  · have hc := cut_913 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega

theorem node_0345 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 221) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-175 : ℤ) := by
    have hc := cut_603 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-221 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-175 : ℤ) := by
    have hc := cut_788 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (396 : ℤ) ≤ x 18 ∧ x 18 ≤ (396 : ℤ) := by omega
  have hcases : x 18 = 396 := by omega
  have h18 := hcases
  exact clash h h11 h18 h18 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0346 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 11 ≤ (-83 : ℤ) := by
    have hc := cut_402 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-134 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-175 : ℤ) := by
    have hc := cut_788 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 11 - x 18 ≤ (-175 : ℤ) := by
    have hc := cut_603 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (217 : ℤ) ≤ x 11 ∧ x 11 ≤ (221 : ℤ) := by omega
  have hcases : x 11 = 217 ∨ x 11 = 218 ∨ x 11 = 219 ∨ x 11 = 220 ∨ x 11 = 221 := by omega
  rcases hcases with h11 | h11 | h11 | h11 | h11
  · exact node_0331 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · exact node_0339 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · exact node_0343 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · exact node_0344 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · exact node_0345 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28

theorem node_0347 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 1 - x 7 ≤ (-128 : ℤ) := by
    have hc := cut_386 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 1 ≤ (-1 : ℤ) := by
    omega
  have e2 : x 1 - x 0 ≤ (1 : ℤ) := by
    omega
  have e3 : x 7 - x 1 ≤ (136 : ℤ) := by
    have hc := cut_011 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (129 : ℤ) ≤ x 7 ∧ x 7 ≤ (137 : ℤ) := by omega
  have hcases : x 7 = 129 ∨ x 7 = 130 ∨ x 7 = 131 ∨ x 7 = 132 ∨ x 7 = 133 ∨ x 7 = 134 ∨ x 7 = 135 ∨ x 7 = 136 ∨ x 7 = 137 := by omega
  rcases hcases with h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7
  · exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_0314 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact node_0346 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact clash h h2 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
