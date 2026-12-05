/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case6Direct.Cuts00

public section
namespace LeapsInBounds.Proofs.Golomb586Case6Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false

theorem node_0002 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 16) (h25 : x 25 = 572) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 454) : False := by
  exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0001 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 16) (h25 : x 25 = 572) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) : False := by
  have blo : (454 : ℤ) ≤ x 21 := by
    have hc := cut6_2 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have bhi : x 21 ≤ (454 : ℤ) := by
    have hc := cut6_3 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have h21 : x 21 = 454 := by omega
  exact node_0002 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_0004 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 16) (h25 : x 25 = 572) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 455) : False := by
  exact clash h h2 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0003 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 16) (h25 : x 25 = 572) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) : False := by
  have blo : (455 : ℤ) ≤ x 21 := by
    have hc := cut6_4 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have bhi : x 21 ≤ (455 : ℤ) := by
    have hc := cut6_3 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc <;> omega
  have h21 : x 21 = 455 := by omega
  exact node_0004 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_0000 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 16) (h25 : x 25 = 572) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have blo : (131 : ℤ) ≤ x 7 := by
    have hc := cut6_0 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28] at hc <;> omega
  have bhi : x 7 ≤ (132 : ℤ) := by
    have hc := cut6_1 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28] at hc <;> omega
  have hcases : x 7 = 131 ∨ x 7 = 132 := by omega
  rcases hcases with h7 | h7
  · exact node_0001 x h h0 h1 h2 h3 h25 h26 h27 h28 h7
  · exact node_0003 x h h0 h1 h2 h3 h25 h26 h27 h28 h7

end LeapsInBounds.Proofs.Golomb586Case6Direct
