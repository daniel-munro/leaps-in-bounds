import LeapsInBounds.Proofs.SevenTiny
import LeapsInBounds.Proofs.SevenSteps

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY GY.R37

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}


theorem types4 (tr : Tri G) (h : S.card = 4) (hi : IndepLt G S 3) :
    Covered G S pool4 := by
  have deg : ∀ y ∈ S, 1 ≤ dS G S y ∧ dS G S y ≤ 2 :=
    fun _ hy => deg_range (k:=2) (lo:=1) tr two_side (by decide) h hi hy
  have low : ∀ y ∈ S, 1 ≤ dS G S y := fun _ hy => (deg _ hy).1
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have dx := deg _ hx
  have m := card_nonN (G:=G) hx
  have st := indepLt_nonN (k:=2) hx hi
  rcases show dS G S x = 1 ∨ dS G S x = 2 by omega with q|q
  · exact lifting hx tr (by decide) hi low q
      (start_two (by omega) st) step4_1
  · exact lifting hx tr (by decide) hi low q
      (start_one (by omega)) step4_2

theorem types5 (tr : Tri G) (h : S.card = 5) (hi : IndepLt G S 3) :
    Covered G S pool5 := by
  have deg : ∀ y ∈ S, 2 ≤ dS G S y ∧ dS G S y ≤ 2 :=
    fun _ hy => deg_range (k:=2) (lo:=2) tr two_side (by decide) h hi hy
  have low : ∀ y ∈ S, 2 ≤ dS G S y := fun _ hy => (deg _ hy).1
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have dx := deg _ hx
  have m := card_nonN (G:=G) hx
  have st := indepLt_nonN (k:=2) hx hi
  exact lifting hx tr (by decide) hi low (by omega)
    (start_two (by omega) st) step5_2

theorem types8 (tr : Tri G) (h : S.card = 8) (hi : IndepLt G S 4) :
    Covered G S pool8 := by
  have deg : ∀ y ∈ S, 2 ≤ dS G S y ∧ dS G S y ≤ 3 :=
    fun _ hy => deg_range (k:=3) (lo:=2) tr ramseyProp_3_3_6 (by decide) h hi hy
  have low : ∀ y ∈ S, 2 ≤ dS G S y := fun _ hy => (deg _ hy).1
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have dx := deg _ hx
  have m := card_nonN (G:=G) hx
  have st := indepLt_nonN (k:=3) hx hi
  rcases show dS G S x = 2 ∨ dS G S x = 3 by omega with q|q
  · exact lifting hx tr (by decide) hi low q
      (types5 tr (by omega) st) step8_2
  · exact lifting hx tr (by decide) hi low q
      (types4 tr (by omega) st) step8_3

theorem types12 (tr : Tri G) (h : S.card = 12) (hi : IndepLt G S 5) (few : E2 G S < 48) :
    Covered G S pool12 := by
  have deg : ∀ y ∈ S, 3 ≤ dS G S y ∧ dS G S y ≤ 4 :=
    fun _ hy => deg_range (k:=4) (lo:=3) tr ramseyProp_3_4_9 (by decide) h hi hy
  have low : ∀ y ∈ S, 3 ≤ dS G S y := fun _ hy => (deg _ hy).1
  have e : ∃ y ∈ S, dS G S y < 4 := by
    by_contra! bad
    have q := sum_le_sum bad
    rw [sum_const,smul_eq_mul,h] at q
    exact not_le_of_gt few q
  obtain ⟨x,hx,u⟩ := e
  have dx := deg _ hx
  have m := card_nonN (G:=G) hx
  have st := indepLt_nonN (k:=4) hx hi
  exact lifting hx tr (by decide) hi low (by omega)
    (types8 tr (by omega) st) step12_3

theorem types13 (tr : Tri G) (h : S.card = 13) (hi : IndepLt G S 5) :
    Covered G S pool13 := by
  have deg : ∀ y ∈ S, 4 ≤ dS G S y ∧ dS G S y ≤ 4 :=
    fun _ hy => deg_range (k:=4) (lo:=4) tr ramseyProp_3_4_9 (by decide) h hi hy
  have low : ∀ y ∈ S, 4 ≤ dS G S y := fun _ hy => (deg _ hy).1
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have dx := deg _ hx
  have m := card_nonN (G:=G) hx
  have st := indepLt_nonN (k:=4) hx hi
  exact lifting hx tr (by decide) hi low (by omega)
    (types8 tr (by omega) st) step13_4

end LeapsInBounds.Proofs.Seven
