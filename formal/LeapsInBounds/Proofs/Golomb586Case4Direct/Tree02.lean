/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case4Direct.Tree01

public section
namespace LeapsInBounds.Proofs.Golomb586Case4Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false

theorem node_0143 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 172) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_75 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut4_70 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have hcases : x 19 = 410 ∨ x 19 = 411 := by omega
  rcases hcases with h19 | h19
  · exact node_0144 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0145 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0147 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 173) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0148 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 173) (h19 : x 19 = 412) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0146 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 173) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut4_75 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (412 : ℤ) := by
    have hc := cut4_70 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have hcases : x 19 = 411 ∨ x 19 = 412 := by omega
  rcases hcases with h19 | h19
  · exact node_0147 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0148 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0149 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 174) : False := by
  exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0150 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 175) : False := by
  exact clash h h0 h18 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0125 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) : False := by
  have blo : (170 : ℤ) ≤ x 9 := by
    have hc := cut4_68 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have bhi : x 9 ≤ (175 : ℤ) := by
    have hc := cut4_69 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have hcases : x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0126 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0128 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0143 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0146 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0149 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0150 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9

theorem node_0153 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 395) (h9 : x 9 = 171) (h19 : x 19 = 409) : False := by
  exact clash h h18 h25 h19 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0152 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 395) (h9 : x 9 = 171) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_77 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (409 : ℤ) := by
    have hc := cut4_70 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have h19 : x 19 = 409 := by omega
  exact node_0153 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0155 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 395) (h9 : x 9 = 172) (h19 : x 19 = 410) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0154 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 395) (h9 : x 9 = 172) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_75 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_70 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have h19 : x 19 = 410 := by omega
  exact node_0155 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0157 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 395) (h9 : x 9 = 173) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0156 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 395) (h9 : x 9 = 173) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut4_75 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut4_70 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have h19 : x 19 = 411 := by omega
  exact node_0157 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0151 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 395) : False := by
  have blo : (171 : ℤ) ≤ x 9 := by
    have hc := cut4_76 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have bhi : x 9 ≤ (173 : ℤ) := by
    have hc := cut4_69 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have hcases : x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 := by omega
  rcases hcases with h9 | h9 | h9
  · exact node_0152 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0154 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0156 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9

theorem node_0069 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) : False := by
  have blo : (391 : ℤ) ≤ x 18 := by
    have hc := cut4_42 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11] at hc <;> omega
  have bhi : x 18 ≤ (395 : ℤ) := by
    have hc := cut4_43 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11] at hc <;> omega
  have hcases : x 18 = 391 ∨ x 18 = 392 ∨ x 18 = 393 ∨ x 18 = 394 ∨ x 18 = 395 := by omega
  rcases hcases with h18 | h18 | h18 | h18 | h18
  · exact node_0070 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18
  · exact node_0091 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18
  · exact node_0108 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18
  · exact node_0125 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18
  · exact node_0151 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18

theorem node_0160 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 392) (h10 : x 10 = 189) : False := by
  exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0161 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 392) (h10 : x 10 = 190) : False := by
  exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0162 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 392) (h10 : x 10 = 191) : False := by
  exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0163 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 392) (h10 : x 10 = 192) : False := by
  exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0159 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 392) : False := by
  have blo : (189 : ℤ) ≤ x 10 := by
    have hc := cut4_79 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have bhi : x 10 ≤ (192 : ℤ) := by
    have hc := cut4_80 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact node_0160 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h10
  · exact node_0161 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h10
  · exact node_0162 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h10
  · exact node_0163 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h10

theorem node_0164 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 393) : False := by
  exact clash h h11 h18 h18 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0166 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 394) (h17 : x 17 = 368) : False := by
  exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0167 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 394) (h17 : x 17 = 369) : False := by
  exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0168 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 394) (h17 : x 17 = 370) : False := by
  exact clash h h2 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0169 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 394) (h17 : x 17 = 371) : False := by
  exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0170 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 394) (h17 : x 17 = 372) : False := by
  exact clash h h2 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0165 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 394) : False := by
  have blo : (368 : ℤ) ≤ x 17 := by
    have hc := cut4_81 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have bhi : x 17 ≤ (372 : ℤ) := by
    have hc := cut4_82 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have hcases : x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17
  · exact node_0166 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h17
  · exact node_0167 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h17
  · exact node_0168 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h17
  · exact node_0169 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h17
  · exact node_0170 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h17

theorem node_0173 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 395) (h9 : x 9 = 171) (h19 : x 19 = 409) : False := by
  exact clash h h18 h25 h19 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0172 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 395) (h9 : x 9 = 171) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_77 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (409 : ℤ) := by
    have hc := cut4_70 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have h19 : x 19 = 409 := by omega
  exact node_0173 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0175 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 395) (h9 : x 9 = 172) (h19 : x 19 = 410) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0174 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 395) (h9 : x 9 = 172) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_75 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_70 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have h19 : x 19 = 410 := by omega
  exact node_0175 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0177 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 395) (h9 : x 9 = 173) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0176 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 395) (h9 : x 9 = 173) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut4_75 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut4_70 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have h19 : x 19 = 411 := by omega
  exact node_0177 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0171 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) (h18 : x 18 = 395) : False := by
  have blo : (171 : ℤ) ≤ x 9 := by
    have hc := cut4_76 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have bhi : x 9 ≤ (173 : ℤ) := by
    have hc := cut4_69 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have hcases : x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 := by omega
  rcases hcases with h9 | h9 | h9
  · exact node_0172 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0174 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0176 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9

theorem node_0158 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 217) : False := by
  have blo : (392 : ℤ) ≤ x 18 := by
    have hc := cut4_78 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11] at hc <;> omega
  have bhi : x 18 ≤ (395 : ℤ) := by
    have hc := cut4_43 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11] at hc <;> omega
  have hcases : x 18 = 392 ∨ x 18 = 393 ∨ x 18 = 394 ∨ x 18 = 395 := by omega
  rcases hcases with h18 | h18 | h18 | h18
  · exact node_0159 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18
  · exact node_0164 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18
  · exact node_0165 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18
  · exact node_0171 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18

theorem node_0180 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 218) (h9 : x 9 = 171) (h19 : x 19 = 409) : False := by
  exact clash h h9 h19 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0179 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 218) (h9 : x 9 = 171) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_85 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have bhi : x 19 ≤ (409 : ℤ) := by
    have hc := cut4_86 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have h19 : x 19 = 409 := by omega
  exact node_0180 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9 h19

theorem node_0182 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 218) (h9 : x 9 = 172) (h19 : x 19 = 410) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0181 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 218) (h9 : x 9 = 172) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_85 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_86 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have h19 : x 19 = 410 := by omega
  exact node_0182 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9 h19

theorem node_0184 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 218) (h9 : x 9 = 173) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0183 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 218) (h9 : x 9 = 173) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut4_85 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut4_86 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have h19 : x 19 = 411 := by omega
  exact node_0184 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9 h19

theorem node_0178 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 218) : False := by
  have blo : (171 : ℤ) ≤ x 9 := by
    have hc := cut4_83 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11] at hc <;> omega
  have bhi : x 9 ≤ (173 : ℤ) := by
    have hc := cut4_84 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11] at hc <;> omega
  have hcases : x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 := by omega
  rcases hcases with h9 | h9 | h9
  · exact node_0179 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9
  · exact node_0181 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9
  · exact node_0183 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9

theorem node_0055 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) : False := by
  have blo : (214 : ℤ) ≤ x 11 := by
    have hc := cut4_33 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc <;> omega
  have bhi : x 11 ≤ (218 : ℤ) := by
    have hc := cut4_34 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc <;> omega
  have hcases : x 11 = 214 ∨ x 11 = 215 ∨ x 11 = 216 ∨ x 11 = 217 ∨ x 11 = 218 := by omega
  rcases hcases with h11 | h11 | h11 | h11 | h11
  · exact node_0056 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11
  · exact node_0058 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11
  · exact node_0069 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11
  · exact node_0158 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11
  · exact node_0178 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11

theorem node_0185 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 457) : False := by
  exact clash h h2 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0050 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) : False := by
  have blo : (452 : ℤ) ≤ x 21 := by
    have hc := cut4_31 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have bhi : x 21 ≤ (457 : ℤ) := by
    have hc := cut4_32 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have hcases : x 21 = 452 ∨ x 21 = 453 ∨ x 21 = 454 ∨ x 21 = 455 ∨ x 21 = 456 ∨ x 21 = 457 := by omega
  rcases hcases with h21 | h21 | h21 | h21 | h21 | h21
  · exact node_0051 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0052 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0053 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0054 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0055 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0185 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_0187 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 454) : False := by
  exact clash h h2 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0190 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 172) (h19 : x 19 = 409) : False := by
  exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0191 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 172) (h19 : x 19 = 410) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0189 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 172) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_91 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_92 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have hcases : x 19 = 409 ∨ x 19 = 410 := by omega
  rcases hcases with h19 | h19
  · exact node_0190 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0191 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0193 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 173) (h19 : x 19 = 409) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0194 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 173) (h19 : x 19 = 410) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0195 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 173) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0192 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 173) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_93 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut4_92 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have hcases : x 19 = 409 ∨ x 19 = 410 ∨ x 19 = 411 := by omega
  rcases hcases with h19 | h19 | h19
  · exact node_0193 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0194 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0195 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0197 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 174) (h19 : x 19 = 410) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0198 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 174) (h19 : x 19 = 411) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0199 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 174) (h19 : x 19 = 412) : False := by
  exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0196 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 174) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_93 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (412 : ℤ) := by
    have hc := cut4_92 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have hcases : x 19 = 410 ∨ x 19 = 411 ∨ x 19 = 412 := by omega
  rcases hcases with h19 | h19 | h19
  · exact node_0197 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0198 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0199 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0201 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 175) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0202 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 175) (h19 : x 19 = 412) : False := by
  exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0203 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 175) (h19 : x 19 = 413) : False := by
  exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0200 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 175) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut4_93 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (413 : ℤ) := by
    have hc := cut4_94 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have hcases : x 19 = 411 ∨ x 19 = 412 ∨ x 19 = 413 := by omega
  rcases hcases with h19 | h19 | h19
  · exact node_0201 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0202 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0203 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0205 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 176) (h19 : x 19 = 412) : False := by
  exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0206 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 176) (h19 : x 19 = 413) : False := by
  exact clash h h2 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0204 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) (h9 : x 9 = 176) : False := by
  have blo : (412 : ℤ) ≤ x 19 := by
    have hc := cut4_95 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (413 : ℤ) := by
    have hc := cut4_96 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have hcases : x 19 = 412 ∨ x 19 = 413 := by omega
  rcases hcases with h19 | h19
  · exact node_0205 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0206 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0188 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) : False := by
  have blo : (172 : ℤ) ≤ x 9 := by
    have hc := cut4_89 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc <;> omega
  have bhi : x 9 ≤ (176 : ℤ) := by
    have hc := cut4_90 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc <;> omega
  have hcases : x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9
  · exact node_0189 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_0192 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_0196 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_0200 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_0204 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9

theorem node_0207 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 456) : False := by
  exact clash h h2 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0186 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) : False := by
  have blo : (454 : ℤ) ≤ x 21 := by
    have hc := cut4_87 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have bhi : x 21 ≤ (456 : ℤ) := by
    have hc := cut4_88 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have hcases : x 21 = 454 ∨ x 21 = 455 ∨ x 21 = 456 := by omega
  rcases hcases with h21 | h21 | h21
  · exact node_0187 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0188 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0207 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_0000 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have blo : (128 : ℤ) ≤ x 7 := by
    have hc := cut4_0 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28] at hc <;> omega
  have bhi : x 7 ≤ (133 : ℤ) := by
    have hc := cut4_1 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28] at hc <;> omega
  have hcases : x 7 = 128 ∨ x 7 = 129 ∨ x 7 = 130 ∨ x 7 = 131 ∨ x 7 = 132 ∨ x 7 = 133 := by omega
  rcases hcases with h7 | h7 | h7 | h7 | h7 | h7
  · exact node_0001 x h h0 h1 h2 h3 h25 h26 h27 h28 h7
  · exact node_0010 x h h0 h1 h2 h3 h25 h26 h27 h28 h7
  · exact node_0030 x h h0 h1 h2 h3 h25 h26 h27 h28 h7
  · exact node_0043 x h h0 h1 h2 h3 h25 h26 h27 h28 h7
  · exact node_0050 x h h0 h1 h2 h3 h25 h26 h27 h28 h7
  · exact node_0186 x h h0 h1 h2 h3 h25 h26 h27 h28 h7

end LeapsInBounds.Proofs.Golomb586Case4Direct
