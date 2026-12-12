/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case4Direct.Tree00

public section
namespace LeapsInBounds.Proofs.Golomb586Case4Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false

theorem node_0072 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 32) (h24 : x 24 = 548) : False := by
  have blo : (75 : ℤ) ≤ x 5 := by
    have hc := cut4_48 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4, h24] at hc <;> omega
  have bhi : x 5 ≤ (76 : ℤ) := by
    have hc := cut4_49 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4, h24] at hc <;> omega
  have hcases : x 5 = 75 ∨ x 5 = 76 := by omega
  rcases hcases with h5 | h5
  · exact node_0073 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h24 h5
  · exact node_0075 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h24 h5

theorem node_0071 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 32) : False := by
  have blo : (548 : ℤ) ≤ x 24 := by
    have hc := cut4_46 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4] at hc <;> omega
  have bhi : x 24 ≤ (548 : ℤ) := by
    have hc := cut4_47 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4] at hc <;> omega
  have h24 : x 24 = 548 := by omega
  exact node_0072 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h24

theorem node_0078 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 33) (h24 : x 24 = 548) : False := by
  exact clash h h3 h24 h4 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0079 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 33) (h24 : x 24 = 549) : False := by
  exact clash h h2 h24 h4 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0077 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 33) : False := by
  have blo : (548 : ℤ) ≤ x 24 := by
    have hc := cut4_46 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4] at hc <;> omega
  have bhi : x 24 ≤ (549 : ℤ) := by
    have hc := cut4_47 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4] at hc <;> omega
  have hcases : x 24 = 548 ∨ x 24 = 549 := by omega
  rcases hcases with h24 | h24
  · exact node_0078 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h24
  · exact node_0079 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h24

theorem node_0081 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 34) (h24 : x 24 = 548) : False := by
  exact clash h h2 h24 h4 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0082 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 34) (h24 : x 24 = 549) : False := by
  exact clash h h0 h24 h4 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0083 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 34) (h24 : x 24 = 550) : False := by
  exact clash h h1 h24 h4 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0080 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 34) : False := by
  have blo : (548 : ℤ) ≤ x 24 := by
    have hc := cut4_46 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4] at hc <;> omega
  have bhi : x 24 ≤ (550 : ℤ) := by
    have hc := cut4_47 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4] at hc <;> omega
  have hcases : x 24 = 548 ∨ x 24 = 549 ∨ x 24 = 550 := by omega
  rcases hcases with h24 | h24 | h24
  · exact node_0081 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h24
  · exact node_0082 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h24
  · exact node_0083 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h24

theorem node_0086 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 35) (h10 : x 10 = 189) (h17 : x 17 = 368) : False := by
  exact clash h h3 h17 h4 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_0087 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 35) (h10 : x 10 = 189) (h17 : x 17 = 369) : False := by
  exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0088 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 35) (h10 : x 10 = 189) (h17 : x 17 = 370) : False := by
  exact clash h h4 h11 h10 h17 (by decide) (by decide) (by decide) (by decide)

theorem node_0085 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 35) (h10 : x 10 = 189) : False := by
  have blo : (368 : ℤ) ≤ x 17 := by
    have hc := cut4_55 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4, h10] at hc <;> omega
  have bhi : x 17 ≤ (370 : ℤ) := by
    have hc := cut4_56 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4, h10] at hc <;> omega
  have hcases : x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 := by omega
  rcases hcases with h17 | h17 | h17
  · exact node_0086 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h10 h17
  · exact node_0087 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h10 h17
  · exact node_0088 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h10 h17

theorem node_0089 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 35) (h10 : x 10 = 190) : False := by
  exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0090 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 35) (h10 : x 10 = 191) : False := by
  exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0084 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 35) : False := by
  have blo : (189 : ℤ) ≤ x 10 := by
    have hc := cut4_53 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4] at hc <;> omega
  have bhi : x 10 ≤ (191 : ℤ) := by
    have hc := cut4_54 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4] at hc <;> omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 := by omega
  rcases hcases with h10 | h10 | h10
  · exact node_0085 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h10
  · exact node_0089 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h10
  · exact node_0090 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h10

theorem node_0070 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) : False := by
  have blo : (32 : ℤ) ≤ x 4 := by
    have hc := cut4_44 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have bhi : x 4 ≤ (35 : ℤ) := by
    have hc := cut4_45 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have hcases : x 4 = 32 ∨ x 4 = 33 ∨ x 4 = 34 ∨ x 4 = 35 := by omega
  rcases hcases with h4 | h4 | h4 | h4
  · exact node_0071 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4
  · exact node_0077 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4
  · exact node_0080 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4
  · exact node_0084 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4

theorem node_0093 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 170) (h19 : x 19 = 409) : False := by
  exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0092 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 170) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_59 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (409 : ℤ) := by
    have hc := cut4_60 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have h19 : x 19 = 409 := by omega
  exact node_0093 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0095 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 171) (h19 : x 19 = 409) : False := by
  exact clash h h11 h19 h18 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0096 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 171) (h19 : x 19 = 410) : False := by
  exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0094 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 171) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_61 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_62 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have hcases : x 19 = 409 ∨ x 19 = 410 := by omega
  rcases hcases with h19 | h19
  · exact node_0095 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0096 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0098 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 172) (h19 : x 19 = 410) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0099 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 172) (h19 : x 19 = 411) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0097 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 172) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_63 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut4_62 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have hcases : x 19 = 410 ∨ x 19 = 411 := by omega
  rcases hcases with h19 | h19
  · exact node_0098 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0099 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0101 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 173) (h19 : x 19 = 410) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0102 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 173) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0103 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 173) (h19 : x 19 = 412) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0100 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 173) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_64 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (412 : ℤ) := by
    have hc := cut4_62 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have hcases : x 19 = 410 ∨ x 19 = 411 ∨ x 19 = 412 := by omega
  rcases hcases with h19 | h19 | h19
  · exact node_0101 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0102 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0103 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0104 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 174) : False := by
  exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0106 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 175) (h19 : x 19 = 413) : False := by
  exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0107 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 175) (h19 : x 19 = 414) : False := by
  exact clash h h2 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0105 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) (h9 : x 9 = 175) : False := by
  have blo : (413 : ℤ) ≤ x 19 := by
    have hc := cut4_65 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (414 : ℤ) := by
    have hc := cut4_66 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have hcases : x 19 = 413 ∨ x 19 = 414 := by omega
  rcases hcases with h19 | h19
  · exact node_0106 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0107 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0091 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 392) : False := by
  have blo : (170 : ℤ) ≤ x 9 := by
    have hc := cut4_57 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have bhi : x 9 ≤ (175 : ℤ) := by
    have hc := cut4_58 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have hcases : x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0092 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0094 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0097 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0100 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0104 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0105 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9

theorem node_0110 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 170) (h19 : x 19 = 409) : False := by
  exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0109 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 170) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_59 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (409 : ℤ) := by
    have hc := cut4_60 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have h19 : x 19 = 409 := by omega
  exact node_0110 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0112 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 171) (h19 : x 19 = 409) : False := by
  exact clash h h18 h25 h19 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0113 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 171) (h19 : x 19 = 410) : False := by
  exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0111 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 171) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_67 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_62 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have hcases : x 19 = 409 ∨ x 19 = 410 := by omega
  rcases hcases with h19 | h19
  · exact node_0112 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0113 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0115 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 172) (h19 : x 19 = 410) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0116 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 172) (h19 : x 19 = 411) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0114 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 172) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_64 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut4_62 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have hcases : x 19 = 410 ∨ x 19 = 411 := by omega
  rcases hcases with h19 | h19
  · exact node_0115 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0116 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0118 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 173) (h19 : x 19 = 410) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0119 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 173) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0120 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 173) (h19 : x 19 = 412) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0117 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 173) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_64 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (412 : ℤ) := by
    have hc := cut4_62 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have hcases : x 19 = 410 ∨ x 19 = 411 ∨ x 19 = 412 := by omega
  rcases hcases with h19 | h19 | h19
  · exact node_0118 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0119 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0120 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0121 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 174) : False := by
  exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0123 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 175) (h19 : x 19 = 413) : False := by
  exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0124 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 175) (h19 : x 19 = 414) : False := by
  exact clash h h2 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0122 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) (h9 : x 9 = 175) : False := by
  have blo : (413 : ℤ) ≤ x 19 := by
    have hc := cut4_65 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (414 : ℤ) := by
    have hc := cut4_66 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have hcases : x 19 = 413 ∨ x 19 = 414 := by omega
  rcases hcases with h19 | h19
  · exact node_0123 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0124 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0108 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 393) : False := by
  have blo : (170 : ℤ) ≤ x 9 := by
    have hc := cut4_57 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have bhi : x 9 ≤ (175 : ℤ) := by
    have hc := cut4_58 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18] at hc <;> omega
  have hcases : x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0109 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0111 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0114 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0117 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0121 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9
  · exact node_0122 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9

theorem node_0127 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 170) (h19 : x 19 = 409) : False := by
  exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0126 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 170) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_59 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (409 : ℤ) := by
    have hc := cut4_70 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have h19 : x 19 = 409 := by omega
  exact node_0127 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0131 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 479) (h6 : x 6 = 103) : False := by
  exact clash h h2 h22 h6 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0132 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 479) (h6 : x 6 = 104) : False := by
  exact clash h h0 h22 h6 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0130 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 479) : False := by
  have blo : (103 : ℤ) ≤ x 6 := by
    have hc := cut4_73 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9, h19, h22] at hc <;> omega
  have bhi : x 6 ≤ (104 : ℤ) := by
    have hc := cut4_74 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9, h19, h22] at hc <;> omega
  have hcases : x 6 = 103 ∨ x 6 = 104 := by omega
  rcases hcases with h6 | h6
  · exact node_0131 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22 h6
  · exact node_0132 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22 h6

theorem node_0134 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 480) (h6 : x 6 = 104) : False := by
  exact clash h h1 h22 h6 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0135 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 480) (h6 : x 6 = 105) : False := by
  exact clash h h0 h22 h6 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0133 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 480) : False := by
  have blo : (104 : ℤ) ≤ x 6 := by
    have hc := cut4_73 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9, h19, h22] at hc <;> omega
  have bhi : x 6 ≤ (105 : ℤ) := by
    have hc := cut4_74 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9, h19, h22] at hc <;> omega
  have hcases : x 6 = 104 ∨ x 6 = 105 := by omega
  rcases hcases with h6 | h6
  · exact node_0134 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22 h6
  · exact node_0135 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22 h6

theorem node_0137 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 481) (h6 : x 6 = 105) : False := by
  exact clash h h1 h22 h6 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0138 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 481) (h6 : x 6 = 106) : False := by
  exact clash h h2 h22 h6 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0136 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 481) : False := by
  have blo : (105 : ℤ) ≤ x 6 := by
    have hc := cut4_73 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9, h19, h22] at hc <;> omega
  have bhi : x 6 ≤ (106 : ℤ) := by
    have hc := cut4_74 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9, h19, h22] at hc <;> omega
  have hcases : x 6 = 105 ∨ x 6 = 106 := by omega
  rcases hcases with h6 | h6
  · exact node_0137 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22 h6
  · exact node_0138 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22 h6

theorem node_0140 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 482) (h6 : x 6 = 106) : False := by
  exact clash h h6 h21 h7 h22 (by decide) (by decide) (by decide) (by decide)

theorem node_0141 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 482) (h6 : x 6 = 107) : False := by
  exact clash h h2 h22 h6 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0139 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) (h22 : x 22 = 482) : False := by
  have blo : (106 : ℤ) ≤ x 6 := by
    have hc := cut4_73 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9, h19, h22] at hc <;> omega
  have bhi : x 6 ≤ (107 : ℤ) := by
    have hc := cut4_74 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9, h19, h22] at hc <;> omega
  have hcases : x 6 = 106 ∨ x 6 = 107 := by omega
  rcases hcases with h6 | h6
  · exact node_0140 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22 h6
  · exact node_0141 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22 h6

theorem node_0129 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 409) : False := by
  have blo : (479 : ℤ) ≤ x 22 := by
    have hc := cut4_71 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9, h19] at hc <;> omega
  have bhi : x 22 ≤ (482 : ℤ) := by
    have hc := cut4_72 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9, h19] at hc <;> omega
  have hcases : x 22 = 479 ∨ x 22 = 480 ∨ x 22 = 481 ∨ x 22 = 482 := by omega
  rcases hcases with h22 | h22 | h22 | h22
  · exact node_0130 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22
  · exact node_0133 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22
  · exact node_0136 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22
  · exact node_0139 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19 h22

theorem node_0142 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) (h19 : x 19 = 410) : False := by
  exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0128 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 171) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_67 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_70 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h9] at hc <;> omega
  have hcases : x 19 = 409 ∨ x 19 = 410 := by omega
  rcases hcases with h19 | h19
  · exact node_0129 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19
  · exact node_0142 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h9 h19

theorem node_0144 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 172) (h19 : x 19 = 410) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0145 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 394) (h9 : x 9 = 172) (h19 : x 19 = 411) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case4Direct
