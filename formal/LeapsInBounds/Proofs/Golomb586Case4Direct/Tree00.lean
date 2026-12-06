/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case4Direct.Cuts04

public section
namespace LeapsInBounds.Proofs.Golomb586Case4Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false

theorem node_0004 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 410) : False := by
  exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0003 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h21 : x 21 = 452) (h9 : x 9 = 171) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_6 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_7 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have h19 : x 19 = 410 := by omega
  exact node_0004 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0006 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h21 : x 21 = 452) (h9 : x 9 = 172) (h19 : x 19 = 411) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0005 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h21 : x 21 = 452) (h9 : x 9 = 172) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut4_8 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut4_7 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have h19 : x 19 = 411 := by omega
  exact node_0006 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0008 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h21 : x 21 = 452) (h9 : x 9 = 173) (h19 : x 19 = 412) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0007 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h21 : x 21 = 452) (h9 : x 9 = 173) : False := by
  have blo : (412 : ℤ) ≤ x 19 := by
    have hc := cut4_9 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (412 : ℤ) := by
    have hc := cut4_7 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have h19 : x 19 = 412 := by omega
  exact node_0008 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0002 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h21 : x 21 = 452) : False := by
  have blo : (171 : ℤ) ≤ x 9 := by
    have hc := cut4_4 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc <;> omega
  have bhi : x 9 ≤ (173 : ℤ) := by
    have hc := cut4_5 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc <;> omega
  have hcases : x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 := by omega
  rcases hcases with h9 | h9 | h9
  · exact node_0003 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_0005 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_0007 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9

theorem node_0009 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h21 : x 21 = 453) : False := by
  exact clash h h3 h21 h7 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0001 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) : False := by
  have blo : (452 : ℤ) ≤ x 21 := by
    have hc := cut4_2 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have bhi : x 21 ≤ (453 : ℤ) := by
    have hc := cut4_3 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have hcases : x 21 = 452 ∨ x 21 = 453 := by omega
  rcases hcases with h21 | h21
  · exact node_0002 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0009 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_0013 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 409) : False := by
  exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0014 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 410) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0012 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 172) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_13 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_14 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have hcases : x 19 = 409 ∨ x 19 = 410 := by omega
  rcases hcases with h19 | h19
  · exact node_0013 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0014 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0016 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 173) (h19 : x 19 = 410) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0017 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 173) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0015 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 173) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_15 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut4_7 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have hcases : x 19 = 410 ∨ x 19 = 411 := by omega
  rcases hcases with h19 | h19
  · exact node_0016 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0017 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0019 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 174) (h19 : x 19 = 411) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0020 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 174) (h19 : x 19 = 412) : False := by
  exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0018 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 174) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut4_15 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (412 : ℤ) := by
    have hc := cut4_7 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have hcases : x 19 = 411 ∨ x 19 = 412 := by omega
  rcases hcases with h19 | h19
  · exact node_0019 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0020 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0022 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 175) (h19 : x 19 = 412) : False := by
  exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0024 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 175) (h19 : x 19 = 413) (h11 : x 11 = 213) : False := by
  exact clash h h9 h19 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0026 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 175) (h19 : x 19 = 413) (h11 : x 11 = 214) (h17 : x 17 = 367) : False := by
  exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0025 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 175) (h19 : x 19 = 413) (h11 : x 11 = 214) : False := by
  have blo : (367 : ℤ) ≤ x 17 := by
    have hc := cut4_20 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11] at hc <;> omega
  have bhi : x 17 ≤ (367 : ℤ) := by
    have hc := cut4_21 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11] at hc <;> omega
  have h17 : x 17 = 367 := by omega
  exact node_0026 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17

theorem node_0023 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 175) (h19 : x 19 = 413) : False := by
  have blo : (213 : ℤ) ≤ x 11 := by
    have hc := cut4_18 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19] at hc <;> omega
  have bhi : x 11 ≤ (214 : ℤ) := by
    have hc := cut4_19 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19] at hc <;> omega
  have hcases : x 11 = 213 ∨ x 11 = 214 := by omega
  rcases hcases with h11 | h11
  · exact node_0024 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11
  · exact node_0025 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11

theorem node_0021 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 175) : False := by
  have blo : (412 : ℤ) ≤ x 19 := by
    have hc := cut4_16 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (413 : ℤ) := by
    have hc := cut4_17 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have hcases : x 19 = 412 ∨ x 19 = 413 := by omega
  rcases hcases with h19 | h19
  · exact node_0022 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_0023 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0011 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) : False := by
  have blo : (172 : ℤ) ≤ x 9 := by
    have hc := cut4_11 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc <;> omega
  have bhi : x 9 ≤ (175 : ℤ) := by
    have hc := cut4_12 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc <;> omega
  have hcases : x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9
  · exact node_0012 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_0015 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_0018 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_0021 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9

theorem node_0027 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) : False := by
  exact clash h h3 h21 h7 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0028 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 453) : False := by
  exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0029 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 454) : False := by
  exact clash h h0 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0010 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) : False := by
  have blo : (451 : ℤ) ≤ x 21 := by
    have hc := cut4_10 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have bhi : x 21 ≤ (454 : ℤ) := by
    have hc := cut4_3 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have hcases : x 21 = 451 ∨ x 21 = 452 ∨ x 21 = 453 ∨ x 21 = 454 := by omega
  rcases hcases with h21 | h21 | h21 | h21
  · exact node_0011 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0027 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0028 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0029 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_0033 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 173) (h19 : x 19 = 409) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0032 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 173) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut4_25 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (409 : ℤ) := by
    have hc := cut4_26 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have h19 : x 19 = 409 := by omega
  exact node_0033 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0035 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 174) (h19 : x 19 = 410) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0034 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 174) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_27 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_28 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have h19 : x 19 = 410 := by omega
  exact node_0035 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0037 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 175) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0036 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 175) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut4_27 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut4_29 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc <;> omega
  have h19 : x 19 = 411 := by omega
  exact node_0037 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_0031 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) : False := by
  have blo : (173 : ℤ) ≤ x 9 := by
    have hc := cut4_23 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc <;> omega
  have bhi : x 9 ≤ (175 : ℤ) := by
    have hc := cut4_24 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc <;> omega
  have hcases : x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9
  · exact node_0032 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_0034 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_0036 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9

theorem node_0038 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) : False := by
  exact clash h h3 h21 h7 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0039 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 452) : False := by
  exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0040 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 453) : False := by
  exact clash h h0 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0041 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 454) : False := by
  exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0042 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 455) : False := by
  exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0030 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) : False := by
  have blo : (450 : ℤ) ≤ x 21 := by
    have hc := cut4_22 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have bhi : x 21 ≤ (455 : ℤ) := by
    have hc := cut4_3 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have hcases : x 21 = 450 ∨ x 21 = 451 ∨ x 21 = 452 ∨ x 21 = 453 ∨ x 21 = 454 ∨ x 21 = 455 := by omega
  rcases hcases with h21 | h21 | h21 | h21 | h21 | h21
  · exact node_0031 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0038 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0039 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0040 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0041 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0042 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_0044 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 451) : False := by
  exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0045 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 452) : False := by
  exact clash h h0 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0046 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 453) : False := by
  exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0047 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 454) : False := by
  exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0048 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 455) : False := by
  exact clash h h1 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0049 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 456) : False := by
  exact clash h h2 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0043 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) : False := by
  have blo : (451 : ℤ) ≤ x 21 := by
    have hc := cut4_30 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have bhi : x 21 ≤ (456 : ℤ) := by
    have hc := cut4_3 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have hcases : x 21 = 451 ∨ x 21 = 452 ∨ x 21 = 453 ∨ x 21 = 454 ∨ x 21 = 455 ∨ x 21 = 456 := by omega
  rcases hcases with h21 | h21 | h21 | h21 | h21 | h21
  · exact node_0044 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0045 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0046 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0047 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0048 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_0049 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_0051 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 452) : False := by
  exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0052 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 453) : False := by
  exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0053 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 454) : False := by
  exact clash h h1 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0054 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 455) : False := by
  exact clash h h2 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0057 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 214) (h9 : x 9 = 172) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut4_37 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_38 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  omega

theorem node_0056 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 214) : False := by
  have blo : (172 : ℤ) ≤ x 9 := by
    have hc := cut4_35 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11] at hc <;> omega
  have bhi : x 9 ≤ (172 : ℤ) := by
    have hc := cut4_36 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11] at hc <;> omega
  have h9 : x 9 = 172 := by omega
  exact node_0057 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9

theorem node_0060 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 215) (h9 : x 9 = 171) (h19 : x 19 = 410) : False := by
  exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0059 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 215) (h9 : x 9 = 171) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_40 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut4_38 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have h19 : x 19 = 410 := by omega
  exact node_0060 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9 h19

theorem node_0062 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 215) (h9 : x 9 = 172) (h19 : x 19 = 410) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0063 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 215) (h9 : x 9 = 172) (h19 : x 19 = 411) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0061 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 215) (h9 : x 9 = 172) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut4_40 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut4_38 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have hcases : x 19 = 410 ∨ x 19 = 411 := by omega
  rcases hcases with h19 | h19
  · exact node_0062 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9 h19
  · exact node_0063 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9 h19

theorem node_0065 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 215) (h9 : x 9 = 173) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0066 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 215) (h9 : x 9 = 173) (h19 : x 19 = 412) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0064 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 215) (h9 : x 9 = 173) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut4_37 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have bhi : x 19 ≤ (412 : ℤ) := by
    have hc := cut4_38 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have hcases : x 19 = 411 ∨ x 19 = 412 := by omega
  rcases hcases with h19 | h19
  · exact node_0065 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9 h19
  · exact node_0066 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9 h19

theorem node_0068 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 215) (h9 : x 9 = 174) (h19 : x 19 = 413) : False := by
  exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0067 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 215) (h9 : x 9 = 174) : False := by
  have blo : (413 : ℤ) ≤ x 19 := by
    have hc := cut4_41 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have bhi : x 19 ≤ (413 : ℤ) := by
    have hc := cut4_38 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h9] at hc <;> omega
  have h19 : x 19 = 413 := by omega
  exact node_0068 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9 h19

theorem node_0058 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 215) : False := by
  have blo : (171 : ℤ) ≤ x 9 := by
    have hc := cut4_39 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11] at hc <;> omega
  have bhi : x 9 ≤ (174 : ℤ) := by
    have hc := cut4_36 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11] at hc <;> omega
  have hcases : x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 := by omega
  rcases hcases with h9 | h9 | h9 | h9
  · exact node_0059 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9
  · exact node_0061 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9
  · exact node_0064 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9
  · exact node_0067 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h9

theorem node_0074 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 32) (h24 : x 24 = 548) (h5 : x 5 = 75) (h23 : x 23 = 510) : False := by
  exact clash h h0 h23 h5 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0073 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 32) (h24 : x 24 = 548) (h5 : x 5 = 75) : False := by
  have blo : (510 : ℤ) ≤ x 23 := by
    have hc := cut4_50 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4, h24, h5] at hc <;> omega
  have bhi : x 23 ≤ (510 : ℤ) := by
    have hc := cut4_51 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4, h24, h5] at hc <;> omega
  have h23 : x 23 = 510 := by omega
  exact node_0074 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h24 h5 h23

theorem node_0076 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 32) (h24 : x 24 = 548) (h5 : x 5 = 76) (h23 : x 23 = 511) : False := by
  exact clash h h2 h23 h5 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0075 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 569) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) (h11 : x 11 = 216) (h18 : x 18 = 391) (h4 : x 4 = 32) (h24 : x 24 = 548) (h5 : x 5 = 76) : False := by
  have blo : (511 : ℤ) ≤ x 23 := by
    have hc := cut4_52 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4, h24, h5] at hc <;> omega
  have bhi : x 23 ≤ (511 : ℤ) := by
    have hc := cut4_51 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h11, h18, h4, h24, h5] at hc <;> omega
  have h23 : x 23 = 511 := by omega
  exact node_0076 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h11 h18 h4 h24 h5 h23

end LeapsInBounds.Proofs.Golomb586Case4Direct
