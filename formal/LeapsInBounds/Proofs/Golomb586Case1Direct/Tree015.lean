/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut47
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree014

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0180 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 482) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_249 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (174 : ℤ) := by
    have hc := cut_115 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (174 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0179 x h h0 h1 h2 h3 h7 h9 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0181 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h9 : x 9 = 169) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 485) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-159 : ℤ) := by
    have hc := cut_273 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 14 - x 21 ≤ (-159 : ℤ) := by
    have hc := cut_277 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (292 : ℤ) ≤ x 14 ∧ x 14 ≤ (296 : ℤ) := by omega
  have hcases : x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 ∨ x 14 = 296 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h11 h19 h14 h22 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h9 h7 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0182 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 485) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_249 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (174 : ℤ) := by
    have hc := cut_115 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (174 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0181 x h h0 h1 h2 h3 h7 h9 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0183 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 18 - x 22 ≤ (-86 : ℤ) := by
    have hc := cut_230 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 18 ≤ (-395 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 22 - x 25 ≤ (-86 : ℤ) := by
    have hc := cut_231 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (481 : ℤ) ≤ x 22 ∧ x 22 ≤ (485 : ℤ) := by omega
  have hcases : x 22 = 481 ∨ x 22 = 482 ∨ x 22 = 483 ∨ x 22 = 484 ∨ x 22 = 485 := by omega
  rcases hcases with h22 | h22 | h22 | h22 | h22
  · exact node_0178 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact node_0180 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h18 h22 h22 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h21 h24 h22 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_0182 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28

theorem node_0184 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h9 : x 9 = 169) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 482) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-159 : ℤ) := by
    have hc := cut_273 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 14 - x 21 ≤ (-159 : ℤ) := by
    have hc := cut_277 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (292 : ℤ) ≤ x 14 ∧ x 14 ≤ (296 : ℤ) := by omega
  have hcases : x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 ∨ x 14 = 296 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h9 h7 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0185 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 482) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_249 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (174 : ℤ) := by
    have hc := cut_110 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (174 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0184 x h h0 h1 h2 h3 h7 h9 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0186 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h9 : x 9 = 169) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 484) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-159 : ℤ) := by
    have hc := cut_273 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 14 - x 21 ≤ (-159 : ℤ) := by
    have hc := cut_277 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (292 : ℤ) ≤ x 14 ∧ x 14 ≤ (296 : ℤ) := by omega
  have hcases : x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 ∨ x 14 = 296 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h9 h7 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0187 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 484) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_249 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (174 : ℤ) := by
    have hc := cut_110 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (174 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0186 x h h0 h1 h2 h3 h7 h9 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0188 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h9 : x 9 = 169) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 485) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-159 : ℤ) := by
    have hc := cut_273 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 14 - x 21 ≤ (-159 : ℤ) := by
    have hc := cut_277 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (292 : ℤ) ≤ x 14 ∧ x 14 ≤ (296 : ℤ) := by omega
  have hcases : x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 ∨ x 14 = 296 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h11 h19 h14 h22 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h9 h7 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0189 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 485) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_249 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (174 : ℤ) := by
    have hc := cut_110 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (174 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0188 x h h0 h1 h2 h3 h7 h9 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0190 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 18 - x 22 ≤ (-86 : ℤ) := by
    have hc := cut_185 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 18 ≤ (-395 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 22 - x 25 ≤ (-86 : ℤ) := by
    have hc := cut_186 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (481 : ℤ) ≤ x 22 ∧ x 22 ≤ (485 : ℤ) := by omega
  have hcases : x 22 = 481 ∨ x 22 = 482 ∨ x 22 = 483 ∨ x 22 = 484 ∨ x 22 = 485 := by omega
  rcases hcases with h22 | h22 | h22 | h22 | h22
  · exact clash h h19 h22 h22 h24 (by decide) (by decide) (by decide) (by decide)
  · exact node_0185 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h18 h22 h22 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0187 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact node_0189 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28

theorem node_0191 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 17 - x 24 ≤ (-177 : ℤ) := by
    have hc := cut_944 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 17 ≤ (-372 : ℤ) := by
    omega
  have e2 : x 18 - x 0 ≤ (395 : ℤ) := by
    omega
  have e3 : x 24 - x 18 ≤ (157 : ℤ) := by
    have hc := cut_184 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (549 : ℤ) ≤ x 24 ∧ x 24 ≤ (552 : ℤ) := by omega
  have hcases : x 24 = 549 ∨ x 24 = 550 ∨ x 24 = 551 ∨ x 24 = 552 := by omega
  rcases hcases with h24 | h24 | h24 | h24
  · exact node_0176 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h11 h18 h17 h24 (by decide) (by decide) (by decide) (by decide)
  · exact node_0183 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0190 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h24 h25 h26 h27 h28

end LeapsInBounds.Proofs.Golomb586Case1Direct
