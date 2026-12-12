/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut00
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut27
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut28
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut29
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut30
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut35
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut39
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut43
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree000

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0012 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 190) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_569 x h
    rw [h0, h1, h2, h3, h7, h10, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-190 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_393 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (366 : ℤ) ≤ x 17 ∧ x 17 ≤ (366 : ℤ) := by omega
  have hcases : x 17 = 366 := by omega
  have h17 := hcases
  exact node_0011 x h h0 h1 h2 h3 h7 h10 h17 h21 h25 h26 h27 h28

theorem node_0013 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_553 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_393 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_569 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (190 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact node_0003 x h h0 h1 h2 h3 h7 h10 h21 h25 h26 h27 h28
  · exact node_0007 x h h0 h1 h2 h3 h7 h10 h21 h25 h26 h27 h28
  · exact node_0010 x h h0 h1 h2 h3 h7 h10 h21 h25 h26 h27 h28
  · exact node_0012 x h h0 h1 h2 h3 h7 h10 h21 h25 h26 h27 h28

theorem node_0014 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 1 - x 7 ≤ (-128 : ℤ) := by
    have hc := cut_377 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 1 ≤ (-1 : ℤ) := by
    omega
  have e2 : x 7 - x 0 ≤ (129 : ℤ) := by
    have hc := cut_375 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (129 : ℤ) ≤ x 7 ∧ x 7 ≤ (129 : ℤ) := by omega
  have hcases : x 7 = 129 := by omega
  have h7 := hcases
  exact node_0013 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28

theorem node_0015 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h21 : x 21 = 451) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 1 - x 7 ≤ (-127 : ℤ) := by
    have hc := cut_378 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 1 ≤ (-1 : ℤ) := by
    omega
  have e2 : x 7 - x 0 ≤ (134 : ℤ) := by
    have hc := cut_375 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (128 : ℤ) ≤ x 7 ∧ x 7 ≤ (134 : ℤ) := by omega
  have hcases : x 7 = 128 ∨ x 7 = 129 ∨ x 7 = 130 ∨ x 7 = 131 ∨ x 7 = 132 ∨ x 7 = 133 ∨ x 7 = 134 := by omega
  rcases hcases with h7 | h7 | h7 | h7 | h7 | h7 | h7
  · have hc := cut_399 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  · exact clash h h0 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h21 h7 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0016 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h21 : x 21 = 452) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 1 - x 7 ≤ (-126 : ℤ) := by
    have hc := cut_379 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 1 ≤ (-1 : ℤ) := by
    omega
  have e2 : x 1 - x 0 ≤ (1 : ℤ) := by
    omega
  have e3 : x 7 - x 1 ≤ (136 : ℤ) := by
    have hc := cut_008 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (127 : ℤ) ≤ x 7 ∧ x 7 ≤ (137 : ℤ) := by omega
  have hcases : x 7 = 127 ∨ x 7 = 128 ∨ x 7 = 129 ∨ x 7 = 130 ∨ x 7 = 131 ∨ x 7 = 132 ∨ x 7 = 133 ∨ x 7 = 134 ∨ x 7 = 135 ∨ x 7 = 136 ∨ x 7 = 137 := by omega
  rcases hcases with h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7
  · have hc := cut_399 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  · exact clash h h0 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h21 h7 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · have hc := cut_388 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  · have hc := cut_387 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega

theorem node_0017 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h21 : x 21 = 453) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 1 - x 7 ≤ (-125 : ℤ) := by
    have hc := cut_380 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 1 ≤ (-1 : ℤ) := by
    omega
  have e2 : x 1 - x 0 ≤ (1 : ℤ) := by
    omega
  have e3 : x 7 - x 1 ≤ (137 : ℤ) := by
    have hc := cut_009 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (126 : ℤ) ≤ x 7 ∧ x 7 ≤ (138 : ℤ) := by omega
  have hcases : x 7 = 126 ∨ x 7 = 127 ∨ x 7 = 128 ∨ x 7 = 129 ∨ x 7 = 130 ∨ x 7 = 131 ∨ x 7 = 132 ∨ x 7 = 133 ∨ x 7 = 134 ∨ x 7 = 135 ∨ x 7 = 136 ∨ x 7 = 137 ∨ x 7 = 138 := by omega
  rcases hcases with h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7
  · have hc := cut_421 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  · exact clash h h0 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h21 h7 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
      have hc := cut_389 x h
      rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
      omega
    have e1 : x 3 - x 7 ≤ (-124 : ℤ) := by
      omega
    have e2 : x 10 - x 3 ≤ (179 : ℤ) := by
      have hc := cut_067 x h
      rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
      omega
    omega
  · have hc := cut_388 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  · exact clash h h2 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0018 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 217) (h18 : x 18 = 392) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_600 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-134 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (454 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_602 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_708 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (192 : ℤ) ≤ x 10 ∧ x 10 ≤ (192 : ℤ) := by omega
  have hcases : x 10 = 192 := by omega
  have h10 := hcases
  exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0019 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 217) (h18 : x 18 = 393) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (90 : ℤ) := by
    have hc := cut_073 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-454 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (454 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_398 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (364 : ℤ) ≤ x 17 ∧ x 17 ≤ (369 : ℤ) := by omega
  have hcases : x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0020 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 217) (h18 : x 18 = 395) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (90 : ℤ) := by
    have hc := cut_073 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-454 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (454 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_398 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (364 : ℤ) ≤ x 17 ∧ x 17 ≤ (369 : ℤ) := by omega
  have hcases : x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0021 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 217) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-175 : ℤ) := by
    have hc := cut_599 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-217 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-175 : ℤ) := by
    have hc := cut_782 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (392 : ℤ) ≤ x 18 ∧ x 18 ≤ (396 : ℤ) := by omega
  have hcases : x 18 = 392 ∨ x 18 = 393 ∨ x 18 = 394 ∨ x 18 = 395 ∨ x 18 = 396 := by omega
  rcases hcases with h18 | h18 | h18 | h18 | h18
  · exact node_0018 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_0019 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact clash h h11 h18 h18 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0020 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · have e0 : x 17 - x 21 ≤ (-85 : ℤ) := by
      have hc := cut_786 x h
      rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
      omega
    have e1 : x 10 - x 17 ≤ (-177 : ℤ) := by
      have hc := cut_874 x h
      rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
      omega
    have e2 : x 7 - x 10 ≤ (-59 : ℤ) := by
      have hc := cut_783 x h
      rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
      omega
    have e3 : x 21 - x 7 ≤ (320 : ℤ) := by
      omega
    omega

theorem node_0022 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 218) (h18 : x 18 = 392) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_598 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-134 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (454 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_602 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_707 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (191 : ℤ) ≤ x 10 ∧ x 10 ≤ (192 : ℤ) := by omega
  have hcases : x 10 = 191 ∨ x 10 = 192 := by omega
  rcases hcases with h10 | h10
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0023 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 218) (h18 : x 18 = 393) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (90 : ℤ) := by
    have hc := cut_072 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-454 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (454 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_602 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (364 : ℤ) ≤ x 17 ∧ x 17 ≤ (370 : ℤ) := by omega
  have hcases : x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
