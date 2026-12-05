/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut00
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut29
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut38
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut39
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut45
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut46
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree001
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree002

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0036 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 220) (h18 : x 18 = 396) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
    have hc := cut_911 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-134 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (454 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_912 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 10 - x 17 ≤ (-178 : ℤ) := by
    have hc := cut_928 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (192 : ℤ) ≤ x 10 ∧ x 10 ≤ (192 : ℤ) := by omega
  have hcases : x 10 = 192 := by omega
  have h10 := hcases
  exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0037 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 220) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-174 : ℤ) := by
    have hc := cut_597 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-220 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-174 : ℤ) := by
    have hc := cut_780 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (394 : ℤ) ≤ x 18 ∧ x 18 ≤ (397 : ℤ) := by omega
  have hcases : x 18 = 394 ∨ x 18 = 395 ∨ x 18 = 396 ∨ x 18 = 397 := by omega
  rcases hcases with h18 | h18 | h18 | h18
  · exact node_0034 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_0035 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · exact node_0036 x h h0 h1 h2 h3 h7 h11 h18 h21 h25 h26 h27 h28
  · have e0 : x 17 - x 21 ≤ (-84 : ℤ) := by
      have hc := cut_785 x h
      rw [h0, h1, h2, h3, h7, h18, h21, h25, h26, h27, h28] at hc
      omega
    have e1 : x 10 - x 17 ≤ (-178 : ℤ) := by
      have hc := cut_929 x h
      rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
      omega
    have e2 : x 7 - x 10 ≤ (-59 : ℤ) := by
      have hc := cut_781 x h
      rw [h0, h1, h2, h3, h7, h18, h21, h25, h26, h27, h28] at hc
      omega
    have e3 : x 21 - x 7 ≤ (320 : ℤ) := by
      omega
    omega

theorem node_0038 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h11 : x 11 = 221) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-174 : ℤ) := by
    have hc := cut_597 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-221 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-174 : ℤ) := by
    have hc := cut_780 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (395 : ℤ) ≤ x 18 ∧ x 18 ≤ (397 : ℤ) := by omega
  have hcases : x 18 = 395 ∨ x 18 = 396 ∨ x 18 = 397 := by omega
  rcases hcases with h18 | h18 | h18
  · have hc := cut_908 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  · exact clash h h11 h18 h18 h25 (by decide) (by decide) (by decide) (by decide)
  · have hc := cut_910 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega

theorem node_0039 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 134) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 11 ≤ (-83 : ℤ) := by
    have hc := cut_397 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-134 : ℤ) := by
    omega
  have e2 : x 7 - x 0 ≤ (134 : ℤ) := by
    omega
  have e3 : x 11 - x 7 ≤ (88 : ℤ) := by
    have hc := cut_013 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (217 : ℤ) ≤ x 11 ∧ x 11 ≤ (222 : ℤ) := by omega
  have hcases : x 11 = 217 ∨ x 11 = 218 ∨ x 11 = 219 ∨ x 11 = 220 ∨ x 11 = 221 ∨ x 11 = 222 := by omega
  rcases hcases with h11 | h11 | h11 | h11 | h11 | h11
  · exact node_0021 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · exact node_0027 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · exact node_0033 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · exact node_0037 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · exact node_0038 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · have e0 : x 19 - x 27 ≤ (-172 : ℤ) := by
      have hc := cut_017 x h
      rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
      omega
    have e1 : x 25 - x 19 ≤ (159 : ℤ) := by
      have hc := cut_006 x h
      rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
      omega
    have e2 : x 27 - x 25 ≤ (12 : ℤ) := by
      omega
    omega

theorem node_0040 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 135) (h11 : x 11 = 219) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-175 : ℤ) := by
    have hc := cut_594 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-219 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-175 : ℤ) := by
    have hc := cut_778 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (394 : ℤ) ≤ x 18 ∧ x 18 ≤ (396 : ℤ) := by omega
  have hcases : x 18 = 394 ∨ x 18 = 395 ∨ x 18 = 396 := by omega
  rcases hcases with h18 | h18 | h18
  · have e0 : x 17 - x 21 ≤ (-85 : ℤ) := by
      have hc := cut_596 x h
      rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
      omega
    have e1 : x 10 - x 17 ≤ (-178 : ℤ) := by
      have hc := cut_927 x h
      rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
      omega
    have e2 : x 7 - x 10 ≤ (-57 : ℤ) := by
      have hc := cut_595 x h
      rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
      omega
    have e3 : x 21 - x 7 ≤ (319 : ℤ) := by
      omega
    omega
  · exact clash h h11 h18 h18 h25 (by decide) (by decide) (by decide) (by decide)
  · have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
      have hc := cut_779 x h
      rw [h0, h1, h2, h3, h7, h18, h21, h25, h26, h27, h28] at hc
      omega
    have e1 : x 3 - x 7 ≤ (-124 : ℤ) := by
      omega
    have e2 : x 10 - x 3 ≤ (181 : ℤ) := by
      have hc := cut_068 x h
      rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
      omega
    omega

theorem node_0041 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 135) (h11 : x 11 = 220) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-175 : ℤ) := by
    have hc := cut_594 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-220 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 18 - x 25 ≤ (-175 : ℤ) := by
    have hc := cut_778 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (395 : ℤ) ≤ x 18 ∧ x 18 ≤ (396 : ℤ) := by omega
  have hcases : x 18 = 395 ∨ x 18 = 396 := by omega
  rcases hcases with h18 | h18
  · have hc := cut_907 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  · have hc := cut_907 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega

theorem node_0042 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 135) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 11 ≤ (-83 : ℤ) := by
    have hc := cut_395 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-135 : ℤ) := by
    omega
  have e2 : x 7 - x 0 ≤ (135 : ℤ) := by
    omega
  have e3 : x 11 - x 7 ≤ (86 : ℤ) := by
    have hc := cut_012 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (218 : ℤ) ≤ x 11 ∧ x 11 ≤ (221 : ℤ) := by omega
  have hcases : x 11 = 218 ∨ x 11 = 219 ∨ x 11 = 220 ∨ x 11 = 221 := by omega
  rcases hcases with h11 | h11 | h11 | h11
  · have e0 : x 7 - x 10 ≤ (-58 : ℤ) := by
      have hc := cut_396 x h
      rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
      omega
    have e1 : x 3 - x 7 ≤ (-124 : ℤ) := by
      omega
    have e2 : x 10 - x 3 ≤ (181 : ℤ) := by
      have hc := cut_068 x h
      rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
      omega
    omega
  · exact node_0040 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · exact node_0041 x h h0 h1 h2 h3 h7 h11 h21 h25 h26 h27 h28
  · have e0 : x 19 - x 27 ≤ (-173 : ℤ) := by
      have hc := cut_016 x h
      rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
      omega
    have e1 : x 25 - x 19 ≤ (158 : ℤ) := by
      have hc := cut_005 x h
      rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
      omega
    have e2 : x 27 - x 25 ≤ (12 : ℤ) := by
      omega
    omega

theorem node_0043 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h21 : x 21 = 454) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 1 - x 7 ≤ (-126 : ℤ) := by
    have hc := cut_384 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 1 ≤ (-1 : ℤ) := by
    omega
  have e2 : x 1 - x 0 ≤ (1 : ℤ) := by
    omega
  have e3 : x 7 - x 1 ≤ (137 : ℤ) := by
    have hc := cut_010 x h
    rw [h0, h1, h2, h3, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (127 : ℤ) ≤ x 7 ∧ x 7 ≤ (138 : ℤ) := by omega
  have hcases : x 7 = 127 ∨ x 7 = 128 ∨ x 7 = 129 ∨ x 7 = 130 ∨ x 7 = 131 ∨ x 7 = 132 ∨ x 7 = 133 ∨ x 7 = 134 ∨ x 7 = 135 ∨ x 7 = 136 ∨ x 7 = 137 ∨ x 7 = 138 := by omega
  rcases hcases with h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7
  · exact clash h h1 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h21 h7 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_0039 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact node_0042 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact clash h h2 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0044 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h9 : x 9 = 169) (h11 : x 11 = 215) (h18 : x 18 = 391) (h19 : x 19 = 410) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-159 : ℤ) := by
    have hc := cut_270 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 14 - x 21 ≤ (-159 : ℤ) := by
    have hc := cut_274 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (292 : ℤ) ≤ x 14 ∧ x 14 ≤ (296 : ℤ) := by omega
  have hcases : x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 ∨ x 14 = 296 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h9 h7 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0045 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 215) (h18 : x 18 = 391) (h19 : x 19 = 410) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_246 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (174 : ℤ) := by
    have hc := cut_112 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (174 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0044 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0046 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h9 : x 9 = 169) (h11 : x 11 = 215) (h18 : x 18 = 392) (h19 : x 19 = 410) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-159 : ℤ) := by
    have hc := cut_271 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 14 - x 21 ≤ (-159 : ℤ) := by
    have hc := cut_275 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (292 : ℤ) ≤ x 14 ∧ x 14 ≤ (296 : ℤ) := by omega
  have hcases : x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 ∨ x 14 = 296 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h9 h7 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0047 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 215) (h18 : x 18 = 392) (h19 : x 19 = 410) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_247 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (174 : ℤ) := by
    have hc := cut_113 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (174 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0046 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
