/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut26
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut27
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut42
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut43
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree076

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0924 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 28) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_863 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (28 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_369 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (188 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h4 h19 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0925 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 30) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_862 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (30 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_368 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (190 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h4 h19 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0926 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 31) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_861 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (31 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_367 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (191 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h4 h19 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0927 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 33) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_860 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (33 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_366 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0928 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 34) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_860 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (34 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_366 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0929 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 35) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_859 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (35 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_365 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0930 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 168) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_364 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_854 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e2 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e3 : x 9 - x 0 ≤ (168 : ℤ) := by
    omega
  have e4 : x 4 - x 9 ≤ (-133 : ℤ) := by
    have hc := cut_466 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (27 : ℤ) ≤ x 4 ∧ x 4 ≤ (35 : ℤ) := by omega
  have hcases : x 4 = 27 ∨ x 4 = 28 ∨ x 4 = 29 ∨ x 4 = 30 ∨ x 4 = 31 ∨ x 4 = 32 ∨ x 4 = 33 ∨ x 4 = 34 ∨ x 4 = 35 := by omega
  rcases hcases with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · exact clash h h3 h18 h4 h19 (by decide) (by decide) (by decide) (by decide)
  · exact node_0924 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h4 h18 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact node_0925 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0926 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h4 h18 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_0927 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0928 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0929 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28

theorem node_0931 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-155 : ℤ) := by
    have hc := cut_451 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_177 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (166 : ℤ) ≤ x 9 ∧ x 9 ≤ (176 : ℤ) := by omega
  have hcases : x 9 = 166 ∨ x 9 = 167 ∨ x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0923 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0930 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0932 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 167) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 412) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-160 : ℤ) := by
    have hc := cut_544 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (456 : ℤ) := by
    omega
  have e3 : x 14 - x 21 ≤ (-160 : ℤ) := by
    have hc := cut_549 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (292 : ℤ) ≤ x 14 ∧ x 14 ≤ (296 : ℤ) := by omega
  have hcases : x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 ∨ x 14 = 296 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h2 h9 h7 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h9 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0933 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 412) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-155 : ℤ) := by
    have hc := cut_450 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_311 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (166 : ℤ) ≤ x 9 ∧ x 9 ≤ (176 : ℤ) := by omega
  have hcases : x 9 = 166 ∨ x 9 = 167 ∨ x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h2 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0932 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0934 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-156 : ℤ) := by
    have hc := cut_524 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_311 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (167 : ℤ) ≤ x 9 ∧ x 9 ≤ (176 : ℤ) := by omega
  have hcases : x 9 = 167 ∨ x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0935 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 414) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-157 : ℤ) := by
    have hc := cut_523 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (176 : ℤ) := by
    have hc := cut_325 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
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
  · exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h19 h11 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h9 h25 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
