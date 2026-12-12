/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor123
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor124
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor125
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor126
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor127
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor128
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor129
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor130
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor131
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor132
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor133
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor134
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor135
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor136
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Anchor137
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts043

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem exclude_forward (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have blo : (123 : ℤ) ≤ x 7 := by
    have hc := cut5_0723 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28] at hc <;> omega
  have bhi : x 7 ≤ (137 : ℤ) := by
    have hc := cut5_0869 x h
    simp only [h0, h1, h2, h3, h25, h26, h27, h28] at hc <;> omega
  have hc : x 7 = 123 ∨ x 7 = 124 ∨ x 7 = 125 ∨ x 7 = 126 ∨ x 7 = 127 ∨ x 7 = 128 ∨ x 7 = 129 ∨ x 7 = 130 ∨ x 7 = 131 ∨ x 7 = 132 ∨ x 7 = 133 ∨ x 7 = 134 ∨ x 7 = 135 ∨ x 7 = 136 ∨ x 7 = 137 := by omega
  rcases hc with h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7 | h7
  · exact close_x123 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x124 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x125 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x126 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x127 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x128 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x129 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x130 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x131 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x132 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x133 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x134 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x135 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x136 x h h0 h1 h2 h3 h7 h25 h26 h27 h28
  · exact close_x137 x h h0 h1 h2 h3 h7 h25 h26 h27 h28

theorem exclude_reverse (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 2) (h2 : x 2 = 7) (h3 : x 3 = 15) (h25 : x 25 = 575) (h26 : x 26 = 581) (h27 : x 27 = 584) (h28 : x 28 = 585) : False := by
  apply exclude_forward (mirror x) (mirror_valid x h)
  · change 585 - x 28 = 0
    omega
  · change 585 - x 27 = 1
    omega
  · change 585 - x 26 = 4
    omega
  · change 585 - x 25 = 10
    omega
  · change 585 - x 3 = 570
    omega
  · change 585 - x 2 = 578
    omega
  · change 585 - x 1 = 583
    omega
  · change 585 - x 0 = 585
    omega

theorem exclude_case5_0 {s : Finset ℕ} (hs : s.card = 29) (hg : Golomb.IsGolomb s)
    (ha1 : s.orderEmbOfFin hs 1 - s.orderEmbOfFin hs 0 = 1)
    (ha2 : s.orderEmbOfFin hs 2 - s.orderEmbOfFin hs 0 = 4)
    (ha3 : s.orderEmbOfFin hs 3 - s.orderEmbOfFin hs 0 = 10)
    (ha25 : s.orderEmbOfFin hs 25 - s.orderEmbOfFin hs 0 = 570)
    (ha26 : s.orderEmbOfFin hs 26 - s.orderEmbOfFin hs 0 = 578)
    (ha27 : s.orderEmbOfFin hs 27 - s.orderEmbOfFin hs 0 = 583)
    (ha28 : s.orderEmbOfFin hs 28 - s.orderEmbOfFin hs 0 = 585)
    : False := by
  let a := s.orderEmbOfFin hs
  let x : Coord := fun i => (a i : ℤ) - (a 0 : ℤ)
  have h : Valid x := valid_of_ruler hs hg ha28
  have h0 := h.first
  have h28 := h.last
  have h1 : x 1 = 1 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 1)
    change a 1 - a 0 = 1 at ha1
    dsimp [x]
    omega
  have h2 : x 2 = 4 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 2)
    change a 2 - a 0 = 4 at ha2
    dsimp [x]
    omega
  have h3 : x 3 = 10 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 3)
    change a 3 - a 0 = 10 at ha3
    dsimp [x]
    omega
  have h25 : x 25 = 570 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 25)
    change a 25 - a 0 = 570 at ha25
    dsimp [x]
    omega
  have h26 : x 26 = 578 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 26)
    change a 26 - a 0 = 578 at ha26
    dsimp [x]
    omega
  have h27 : x 27 = 583 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 27)
    change a 27 - a 0 = 583 at ha27
    dsimp [x]
    omega
  exact exclude_forward x h h0 h1 h2 h3 h25 h26 h27 h28

theorem exclude_case5_1 {s : Finset ℕ} (hs : s.card = 29) (hg : Golomb.IsGolomb s)
    (ha1 : s.orderEmbOfFin hs 1 - s.orderEmbOfFin hs 0 = 2)
    (ha2 : s.orderEmbOfFin hs 2 - s.orderEmbOfFin hs 0 = 7)
    (ha3 : s.orderEmbOfFin hs 3 - s.orderEmbOfFin hs 0 = 15)
    (ha25 : s.orderEmbOfFin hs 25 - s.orderEmbOfFin hs 0 = 575)
    (ha26 : s.orderEmbOfFin hs 26 - s.orderEmbOfFin hs 0 = 581)
    (ha27 : s.orderEmbOfFin hs 27 - s.orderEmbOfFin hs 0 = 584)
    (ha28 : s.orderEmbOfFin hs 28 - s.orderEmbOfFin hs 0 = 585)
    : False := by
  let a := s.orderEmbOfFin hs
  let x : Coord := fun i => (a i : ℤ) - (a 0 : ℤ)
  have h : Valid x := valid_of_ruler hs hg ha28
  have h0 := h.first
  have h28 := h.last
  have h1 : x 1 = 2 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 1)
    change a 1 - a 0 = 2 at ha1
    dsimp [x]
    omega
  have h2 : x 2 = 7 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 2)
    change a 2 - a 0 = 7 at ha2
    dsimp [x]
    omega
  have h3 : x 3 = 15 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 3)
    change a 3 - a 0 = 15 at ha3
    dsimp [x]
    omega
  have h25 : x 25 = 575 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 25)
    change a 25 - a 0 = 575 at ha25
    dsimp [x]
    omega
  have h26 : x 26 = 581 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 26)
    change a 26 - a 0 = 581 at ha26
    dsimp [x]
    omega
  have h27 : x 27 = 584 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 27)
    change a 27 - a 0 = 584 at ha27
    dsimp [x]
    omega
  exact exclude_reverse x h h0 h1 h2 h3 h25 h26 h27 h28


end LeapsInBounds.Proofs.Golomb586Case5Direct

#print axioms LeapsInBounds.Proofs.Golomb586Case5Direct.exclude_case5_0
#print axioms LeapsInBounds.Proofs.Golomb586Case5Direct.exclude_case5_1
