module

public import LeapsInBounds.Proofs.U11.Ring
public import LeapsInBounds.Proofs.U11.Pair
public import LeapsInBounds.Proofs.U11.Finish

/-!
# Eleven points determine at most twenty-three unit distances

Deletion shows a counterexample has minimum degree four. Ring counting and
the hexagon argument from the ten-point proof limit the maximum degree to
five. Counting common neighbors among four degree-five vertices produces
an adjacent pair of them with two common neighbors. An edge between the
two sets of private neighbors forces three incompatible rhombi. Without
such an edge, two distinct points have three common unit neighbors.
-/

namespace LeapsInBounds.Proofs.UnitDistanceEleven
open Finset U10 U11 LeapsInBounds.UnitDistance

public theorem upper : UnitDistance.UpperBound 11 23 := by
  classical
  intro s hs
  by_contra! h
  have he : 24 ≤ unitPairs s := h
  have hm (x : Plane) (hx : x ∈ s) : 4 ≤ (near x s).card := by
    have := UnitDistanceTen.upper (s.erase x) (by rw [card_erase_of_mem hx,hs])
    have := erase_count s hx
    omega
  have hl := ring_bound hs he hm
  obtain ⟨a,ha,b,hb,da,db,ab,common⟩ := find_pair hs he hm hl
  have pair : Joined s a b := ⟨hs,hm,hl,ha,hb,da,db,ab,common⟩
  exact pair.impossible

end LeapsInBounds.Proofs.UnitDistanceEleven
