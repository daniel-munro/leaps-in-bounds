/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut30
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut32
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut35
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut39
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut41
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut43
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree012
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree014
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree018

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0228 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h18 : x 18 = 396) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 18 - x 22 ≤ (-84 : ℤ) := by
    have hc := cut_795 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 18 ≤ (-396 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 22 - x 25 ≤ (-84 : ℤ) := by
    have hc := cut_797 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (480 : ℤ) ≤ x 22 ∧ x 22 ≤ (487 : ℤ) := by omega
  have hcases : x 22 = 480 ∨ x 22 = 481 ∨ x 22 = 482 ∨ x 22 = 483 ∨ x 22 = 484 ∨ x 22 = 485 ∨ x 22 = 486 ∨ x 22 = 487 := by omega
  rcases hcases with h22 | h22 | h22 | h22 | h22 | h22 | h22 | h22
  · exact clash h h7 h18 h11 h22 (by decide) (by decide) (by decide) (by decide)
  · exact node_0219 x h h0 h1 h2 h3 h7 h11 h18 h21 h22 h25 h26 h27 h28
  · exact node_0221 x h h0 h1 h2 h3 h7 h11 h18 h21 h22 h25 h26 h27 h28
  · exact node_0223 x h h0 h1 h2 h3 h7 h11 h18 h21 h22 h25 h26 h27 h28
  · exact node_0224 x h h0 h1 h2 h3 h7 h11 h18 h21 h22 h25 h26 h27 h28
  · exact node_0226 x h h0 h1 h2 h3 h7 h11 h18 h21 h22 h25 h26 h27 h28
  · exact node_0227 x h h0 h1 h2 h3 h7 h11 h18 h21 h22 h25 h26 h27 h28
  · exact clash h h7 h22 h11 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0229 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h10 : x 10 = 192) (h11 : x 11 = 217) (h18 : x 18 = 397) (h21 : x 21 = 455) (h22 : x 22 = 482) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_875 x h
    rw [h0, h1, h2, h3, h7, h10, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-192 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-86 : ℤ) := by
    have hc := cut_796 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (369 : ℤ) ≤ x 17 ∧ x 17 ≤ (369 : ℤ) := by omega
  have hcases : x 17 = 369 := by omega
  have h17 := hcases
  exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0230 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h18 : x 18 = 397) (h21 : x 21 = 455) (h22 : x 22 = 482) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_824 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-86 : ℤ) := by
    have hc := cut_796 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_875 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (192 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact node_0229 x h h0 h1 h2 h3 h7 h10 h11 h18 h21 h22 h25 h26 h27 h28

theorem node_0231 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h10 : x 10 = 192) (h11 : x 11 = 217) (h18 : x 18 = 397) (h21 : x 21 = 455) (h22 : x 22 = 483) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_875 x h
    rw [h0, h1, h2, h3, h7, h10, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-192 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_793 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (369 : ℤ) ≤ x 17 ∧ x 17 ≤ (370 : ℤ) := by omega
  have hcases : x 17 = 369 ∨ x 17 = 370 := by omega
  rcases hcases with h17 | h17
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0232 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h18 : x 18 = 397) (h21 : x 21 = 455) (h22 : x 22 = 483) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_824 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_793 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_875 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact node_0231 x h h0 h1 h2 h3 h7 h10 h11 h18 h21 h22 h25 h26 h27 h28
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0233 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h10 : x 10 = 192) (h11 : x 11 = 217) (h18 : x 18 = 397) (h21 : x 21 = 455) (h22 : x 22 = 485) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_875 x h
    rw [h0, h1, h2, h3, h7, h10, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-192 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (192 : ℤ) := by
    omega
  have e3 : x 17 - x 10 ≤ (178 : ℤ) := by
    have hc := cut_034 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (369 : ℤ) ≤ x 17 ∧ x 17 ≤ (370 : ℤ) := by omega
  have hcases : x 17 = 369 ∨ x 17 = 370 := by omega
  rcases hcases with h17 | h17
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0234 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h18 : x 18 = 397) (h21 : x 21 = 455) (h22 : x 22 = 485) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_824 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (182 : ℤ) := by
    have hc := cut_047 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact node_0233 x h h0 h1 h2 h3 h7 h10 h11 h18 h21 h22 h25 h26 h27 h28
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0235 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h18 : x 18 = 397) (h21 : x 21 = 455) (h22 : x 22 = 486) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (89 : ℤ) := by
    have hc := cut_062 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-455 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-86 : ℤ) := by
    have hc := cut_798 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h22, h25, h26, h27, h28] at hc
    omega
  have hrange : (366 : ℤ) ≤ x 17 ∧ x 17 ≤ (369 : ℤ) := by omega
  have hcases : x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 := by omega
  rcases hcases with h17 | h17 | h17 | h17
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0236 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h18 : x 18 = 397) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 18 - x 22 ≤ (-85 : ℤ) := by
    have hc := cut_795 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 18 ≤ (-397 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 22 - x 25 ≤ (-85 : ℤ) := by
    have hc := cut_797 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (482 : ℤ) ≤ x 22 ∧ x 22 ≤ (486 : ℤ) := by omega
  have hcases : x 22 = 482 ∨ x 22 = 483 ∨ x 22 = 484 ∨ x 22 = 485 ∨ x 22 = 486 := by omega
  rcases hcases with h22 | h22 | h22 | h22 | h22
  · exact node_0230 x h h0 h1 h2 h3 h7 h11 h18 h21 h22 h25 h26 h27 h28
  · exact node_0232 x h h0 h1 h2 h3 h7 h11 h18 h21 h22 h25 h26 h27 h28
  · exact clash h h18 h22 h22 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0234 x h h0 h1 h2 h3 h7 h11 h18 h21 h22 h25 h26 h27 h28
  · exact node_0235 x h h0 h1 h2 h3 h7 h11 h18 h21 h22 h25 h26 h27 h28

theorem node_0237 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-174 : ℤ) := by
    have hc := cut_603 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-217 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-174 : ℤ) := by
    have hc := cut_788 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (391 : ℤ) ≤ x 18 ∧ x 18 ≤ (397 : ℤ) := by omega
  have hcases : x 18 = 391 ∨ x 18 = 392 ∨ x 18 = 393 ∨ x 18 = 394 ∨ x 18 = 395 ∨ x 18 = 396 ∨ x 18 = 397 := by omega
  rcases hcases with h18 | h18 | h18 | h18 | h18 | h18 | h18
  · exact node_0154 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_0172 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_0175 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact clash h h11 h18 h18 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0217 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_0228 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_0236 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28

theorem node_0238 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 218) (h18 : x 18 = 392) (h19 : x 19 = 410) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_650 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_607 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_711 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (188 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0239 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 218) (h18 : x 18 = 392) (h19 : x 19 = 412) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-177 : ℤ) := by
    have hc := cut_649 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_606 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_710 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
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
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
