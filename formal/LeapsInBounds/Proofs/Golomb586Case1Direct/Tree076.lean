/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut41
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut42
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree075

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0912 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 28) (h7 : x 7 = 132) (h9 : x 9 = 169) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_852 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (28 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_206 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (188 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 := by omega
  rcases hcases with h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0913 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 30) (h7 : x 7 = 132) (h9 : x 9 = 169) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_851 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (30 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_205 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (190 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact clash h h0 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0914 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 31) (h7 : x 7 = 132) (h9 : x 9 = 169) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_850 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (31 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_203 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (191 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10
  · exact clash h h1 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0915 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 33) (h7 : x 7 = 132) (h9 : x 9 = 169) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_849 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (33 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_201 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h10 h10 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0916 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 34) (h7 : x 7 = 132) (h9 : x 9 = 169) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_849 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (34 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_201 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h10 h10 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0917 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 35) (h7 : x 7 = 132) (h9 : x 9 = 169) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_848 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (35 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_199 x h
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
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0918 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 36) (h7 : x 7 = 132) (h9 : x 9 = 169) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_842 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (36 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_192 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (196 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 ∨ x 10 = 196 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h9 h10 h10 h11 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h9 h4 h10 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0919 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 169) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 4 ≤ (160 : ℤ) := by
    have hc := cut_190 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_835 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e2 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e3 : x 9 - x 0 ≤ (169 : ℤ) := by
    omega
  have e4 : x 4 - x 9 ≤ (-133 : ℤ) := by
    have hc := cut_244 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (27 : ℤ) ≤ x 4 ∧ x 4 ≤ (36 : ℤ) := by omega
  have hcases : x 4 = 27 ∨ x 4 = 28 ∨ x 4 = 29 ∨ x 4 = 30 ∨ x 4 = 31 ∨ x 4 = 32 ∨ x 4 = 33 ∨ x 4 = 34 ∨ x 4 = 35 ∨ x 4 = 36 := by omega
  rcases hcases with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4
  · exact clash h h4 h18 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact node_0912 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h4 h18 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact node_0913 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0914 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h4 h18 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_0915 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0916 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0917 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0918 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28

theorem node_0920 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-155 : ℤ) := by
    have hc := cut_252 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (175 : ℤ) := by
    have hc := cut_118 x h
    rw [h0, h1, h2, h3, h7, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (166 : ℤ) ≤ x 9 ∧ x 9 ≤ (175 : ℤ) := by omega
  have hcases : x 9 = 166 ∨ x 9 = 167 ∨ x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0906 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact node_0911 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h2 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0919 x h h0 h1 h2 h3 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0921 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 31) (h7 : x 7 = 132) (h9 : x 9 = 166) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_458 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (31 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_374 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (189 : ℤ) := by omega
  have hcases : x 10 = 189 := by omega
  have h10 := hcases
  exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_0922 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h4 : x 4 = 33) (h7 : x 7 = 132) (h9 : x 9 = 166) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_457 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e2 : x 4 - x 0 ≤ (33 : ℤ) := by
    omega
  have e3 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_373 x h
    rw [h0, h1, h2, h3, h4, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (191 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 := by omega
  rcases hcases with h10 | h10 | h10
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h10 h4 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0923 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 132) (h9 : x 9 = 166) (h11 : x 11 = 217) (h18 : x 18 = 395) (h19 : x 19 = 411) (h21 : x 21 = 456) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 4 ≤ (158 : ℤ) := by
    have hc := cut_372 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 7 - x 10 ≤ (-57 : ℤ) := by
    have hc := cut_456 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e2 : x 0 - x 7 ≤ (-132 : ℤ) := by
    omega
  have e3 : x 9 - x 0 ≤ (166 : ℤ) := by
    omega
  have e4 : x 4 - x 9 ≤ (-133 : ℤ) := by
    have hc := cut_467 x h
    rw [h0, h1, h2, h3, h7, h9, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (31 : ℤ) ≤ x 4 ∧ x 4 ≤ (33 : ℤ) := by omega
  have hcases : x 4 = 31 ∨ x 4 = 32 ∨ x 4 = 33 := by omega
  rcases hcases with h4 | h4 | h4
  · exact node_0921 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28
  · exact clash h h4 h18 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_0922 x h h0 h1 h2 h3 h4 h7 h9 h11 h18 h19 h21 h25 h26 h27 h28

end LeapsInBounds.Proofs.Golomb586Case1Direct
