module

public import LeapsInBounds.Proofs.U13.Center
public import LeapsInBounds.Proofs.U13.Ring
public import LeapsInBounds.Proofs.U13.Phases
public import LeapsInBounds.Proofs.U13.Finish

/-!
# Thirteen points determine at most thirty unit distances

Two deletions show that vertices of degree four form an independent set.
A carefully chosen degree-five vertex has two groups of neighbors on its
unit circle. The displacements of six further points from that vertex
exhaust all sums of one displacement from each group. This leaves too few
possible contacts for the last point.
-/

namespace LeapsInBounds.Proofs.UnitDistanceThirteen
open Finset U10 U13 LeapsInBounds.UnitDistance
open Classical

private theorem constraints {s : Finset Plane} (hs : s.card = 13) (he : 31 ≤ unitPairs s) :
    Counter s := by
  refine ⟨hs,he,?_,?_⟩
  · intro x hx
    have := UnitDistanceTwelve.upper (s.erase x) (by rw [card_erase_of_mem hx,hs])
    have := erase_count s hx
    omega
  · intro x hx y hy dx dy xy
    have yx : y ≠ x := by intro e; subst y; simp at xy
    have mem : y ∈ s.erase x := mem_erase.mpr ⟨yx,hy⟩
    have deg : (near y s).card = 1 + (near y (s.erase x)).card := by
      have count := near_insert_card y x (s.erase x) (notMem_erase x s)
      rw [insert_erase hx,ite_eq_left ((dist_comm _ _).trans xy)] at count
      exact count
    have := UnitDistanceEleven.upper ((s.erase x).erase y)
      (by rw [card_erase_of_mem mem,card_erase_of_mem hx,hs])
    have := erase_count s hx
    have := erase_count (s.erase x) mem
    omega

public theorem upper : UnitDistance.UpperBound 13 30 := by
  intro s hs
  by_contra! he
  obtain ⟨o,h⟩ := good_exists (constraints hs he)
  obtain ⟨r,d⟩ := good_ring h
  obtain ⟨a,b,split⟩ := split_exists h r d
  exact grid_impossible h (full_grid h split d)

end LeapsInBounds.Proofs.UnitDistanceThirteen
