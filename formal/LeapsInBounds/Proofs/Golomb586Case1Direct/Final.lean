/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree092

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem exclude_forward (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  exact node_1110 x h h0 h1 h2 h3 h25 h26 h27 h28

theorem exclude_reverse (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 2) (h2 : x 2 = 5) (h3 : x 3 = 14) (h25 : x 25 = 574) (h26 : x 26 = 578) (h27 : x 27 = 584) (h28 : x 28 = 585) : False := by
  apply exclude_forward (mirror x) (mirror_valid x h)
  · change 585 - x 28 = 0
    omega
  · change 585 - x 27 = 1
    omega
  · change 585 - x 26 = 7
    omega
  · change 585 - x 25 = 11
    omega
  · change 585 - x 3 = 571
    omega
  · change 585 - x 2 = 580
    omega
  · change 585 - x 1 = 583
    omega
  · change 585 - x 0 = 585
    omega

theorem exclude_case1_0 {s : Finset ℕ} (hs : s.card = 29) (hg : Golomb.IsGolomb s)
    (ha1 : s.orderEmbOfFin hs 1 - s.orderEmbOfFin hs 0 = 1)
    (ha2 : s.orderEmbOfFin hs 2 - s.orderEmbOfFin hs 0 = 7)
    (ha3 : s.orderEmbOfFin hs 3 - s.orderEmbOfFin hs 0 = 11)
    (ha25 : s.orderEmbOfFin hs 25 - s.orderEmbOfFin hs 0 = 571)
    (ha26 : s.orderEmbOfFin hs 26 - s.orderEmbOfFin hs 0 = 580)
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
  have h2 : x 2 = 7 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 2)
    change a 2 - a 0 = 7 at ha2
    dsimp [x]
    omega
  have h3 : x 3 = 11 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 3)
    change a 3 - a 0 = 11 at ha3
    dsimp [x]
    omega
  have h25 : x 25 = 571 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 25)
    change a 25 - a 0 = 571 at ha25
    dsimp [x]
    omega
  have h26 : x 26 = 580 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 26)
    change a 26 - a 0 = 580 at ha26
    dsimp [x]
    omega
  have h27 : x 27 = 583 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 27)
    change a 27 - a 0 = 583 at ha27
    dsimp [x]
    omega
  exact exclude_forward x h h0 h1 h2 h3 h25 h26 h27 h28

theorem exclude_case1_1 {s : Finset ℕ} (hs : s.card = 29) (hg : Golomb.IsGolomb s)
    (ha1 : s.orderEmbOfFin hs 1 - s.orderEmbOfFin hs 0 = 2)
    (ha2 : s.orderEmbOfFin hs 2 - s.orderEmbOfFin hs 0 = 5)
    (ha3 : s.orderEmbOfFin hs 3 - s.orderEmbOfFin hs 0 = 14)
    (ha25 : s.orderEmbOfFin hs 25 - s.orderEmbOfFin hs 0 = 574)
    (ha26 : s.orderEmbOfFin hs 26 - s.orderEmbOfFin hs 0 = 578)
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
  have h2 : x 2 = 5 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 2)
    change a 2 - a 0 = 5 at ha2
    dsimp [x]
    omega
  have h3 : x 3 = 14 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 3)
    change a 3 - a 0 = 14 at ha3
    dsimp [x]
    omega
  have h25 : x 25 = 574 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 25)
    change a 25 - a 0 = 574 at ha25
    dsimp [x]
    omega
  have h26 : x 26 = 578 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 26)
    change a 26 - a 0 = 578 at ha26
    dsimp [x]
    omega
  have h27 : x 27 = 584 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 27)
    change a 27 - a 0 = 584 at ha27
    dsimp [x]
    omega
  exact exclude_reverse x h h0 h1 h2 h3 h25 h26 h27 h28

end LeapsInBounds.Proofs.Golomb586Case1Direct

#print axioms LeapsInBounds.Proofs.Golomb586Case1Direct.exclude_case1_0
#print axioms LeapsInBounds.Proofs.Golomb586Case1Direct.exclude_case1_1
