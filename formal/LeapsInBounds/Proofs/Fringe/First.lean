import LeapsInBounds.Proofs.Fringe.Sparse

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


open LeapsInBounds.Zarankiewicz

namespace CaseA
variable {M : Grid} {i j k t : Ix} (A : CaseA M)
include A

theorem first_pair (w : wt M i = 6) (x : hit M i = 3) :
    ∃ j ∈ misses M i, near M i = near M j := by
  by_contra! bad
  have no (j) (m : j ∈ misses M i) (k) (n : k ∈ near M j)
      (o : k ∈ near M i) (ki : k ≠ i) : k = j := by
    by_contra kj
    have p := near_of_miss m
    have z := A.six w p
    exact bad j m (triangle_same A.good w z m (A.pos z) (A.big w x)
      (A.big z (A.top3 w x p)) o n ki kj)
  let f := fun j => (near M j).erase i
  have pair : (↑(misses M i) : Set Ix).PairwiseDisjoint f := by
    intro j m k n ne
    apply disjoint_left.mpr
    intro t ht gt
    obtain ⟨ti,u⟩ := mem_erase.mp ht
    have v := (mem_erase.mp gt).2
    have s := A.two_step w x m n ne u v ti
    exact ne ((no j m t u s ti).symm.trans (no k n t v s ti))
  let D := (misses M i).biUnion f
  have popD : D.card = 16 := by
    have v := A.big w x
    rw [near_size] at v
    have h (j) (m : j ∈ misses M i) : (f j).card = 4 := by
      have p := near_of_miss m
      unfold f
      rw [card_erase_of_mem (near_comm.mp p),A.big (A.six w p) (A.top3 w x p)]
    unfold D
    rw [card_biUnion pair,sum_const_nat h]
    omega
  have sub : D ⊆ univ \ tall M := by
    intro t ht
    obtain ⟨j,m,r⟩ := mem_biUnion.mp ht
    have u := A.six (A.six w (near_of_miss m)) (mem_erase.mp r).2
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => by have := tall_iff.mp h; omega⟩
  have avoid (t) (ht : t ∈ D) : Disjoint (labels M i) (labels M t) := by
    obtain ⟨j,m,r⟩ := mem_biUnion.mp ht
    obtain ⟨ti,u⟩ := mem_erase.mp r
    have p := near_of_miss m
    exact part_disjoint (coverAt A.good (A.six w p)) (near_comm.mp p) u ti.symm
  have h := A.empty_cap w x D sub avoid
  omega

theorem coherent : Coherent M := by
  intro i w k e v
  rcases A.choice w with x|x
  · obtain ⟨j,h,s⟩ := A.first_pair w x
    exact group_of_two A.good w h s (A.big w x)
      (fun _ hz wz => A.big wz (A.top3 w x hz))
      (fun _ _ wz => A.pos wz) e v
  · exact A.five_same w x e

theorem degrees (i : Ix) : ((atRow M i).card : ℤ) + wt M i = 7 := by
  by_cases v : wt M i = 6
  · rw [six_clique A.coherent v,card_singleton,v];decide
  have l := A.left.rows i
  rw [seven_clique A.good.full (by omega : 7 ≤ wt M i),card_empty]
  omega

theorem few (n : (ones M : ℤ) = 243) : (cliques M).card ≤ 5 := by
  obtain ⟨i,w,x⟩ := A.some_five
  have inS : near M i ∈ cliques M := clique_iff.mpr ⟨_,w,rfl⟩
  have eq := total_cliques A.degrees n
  rw [← add_sum_erase _ _ inS,A.small w x] at eq
  have g (s) (hs : s ∈ (cliques M).erase (near M i)) : s.card = 5 := by
    obtain ⟨ne,k⟩ := mem_erase.mp hs
    obtain ⟨j,v,rfl⟩ := clique_iff.mp k
    have h : j ∉ near M i := fun e => ne (A.five_same w x e).symm
    exact A.big v (A.rest w x v h)
  rw [sum_const_nat g,card_erase_of_mem inS] at eq
  omega

theorem impossible (n : (ones M : ℤ) = 243) : False := by
  apply impossible_cliques A.good A.coherent _ A.degrees (A.few n)
  intro i j _ u _
  have := A.left.rows i
  omega
