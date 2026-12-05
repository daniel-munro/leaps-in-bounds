/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair136_454.Final
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair136_455.Final
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair136_456.Final
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair136_458.Final
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair136_460
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair136_461
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair136_462

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_x136 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 136) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have blo : (446 : ℤ) ≤ x 21 := by
    have hc := cut5_1234 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28] at hc <;> omega
  have bhi : x 21 ≤ (462 : ℤ) := by
    have hc := cut5_0650 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28] at hc <;> omega
  have hc : x 21 = 446 ∨ x 21 = 447 ∨ x 21 = 448 ∨ x 21 = 449 ∨ x 21 = 450 ∨ x 21 = 451 ∨ x 21 = 452 ∨ x 21 = 453 ∨ x 21 = 454 ∨ x 21 = 455 ∨ x 21 = 456 ∨ x 21 = 457 ∨ x 21 = 458 ∨ x 21 = 459 ∨ x 21 = 460 ∨ x 21 = 461 ∨ x 21 = 462 := by omega
  rcases hc with h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21 | h21
  · exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact close_136_454 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact close_136_455 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact close_136_456 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact clash h h3 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · exact close_136_458 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact clash h h3 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)
  · exact close_136_460 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact close_136_461 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28
  · exact close_136_462 x h h0 h1 h2 h3 h7 h21 h25 h26 h27 h28

end LeapsInBounds.Proofs.Golomb586Case5Direct
