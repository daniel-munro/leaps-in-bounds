import LeapsInBounds.Proofs.Fringe.Groups

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


namespace CaseB
variable {M : Grid} {i j z : Ix} (B : CaseB M)
include B

theorem overZ (v : wt M z = 5) (m : i ∈ misses M z) :
    ((atRow M z).filter (fun s => i ∈ s)).card = 1 := by
  have w := (B.zsix v m).1
  have h : (atRow M z).filter (fun s => i ∈ s) = {near M i} := by
    ext s
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨u,y⟩
      have g := atRow_iff.mpr ⟨(atRow_iff.mp u).1,y⟩
      rw [six_clique B.coherent w,mem_singleton] at g
      exact g
    · rintro rfl
      exact ⟨atRow_iff.mpr ⟨clique_iff.mpr ⟨_,w,rfl⟩,
        near_of_miss (miss_comm.mp m)⟩,self_near _ _⟩
  rw [h,card_singleton]

theorem pastZ (v : wt M z = 5) (s : IdxSet) (a : s ∈ atRow M z) :
    (s ∩ misses M z).card = 4 := by
  obtain ⟨c,h⟩ := atRow_iff.mp a
  obtain ⟨i,w,rfl⟩ := clique_iff.mp c
  have n : z ≠ i := by intro d; rw [d] at v; omega
  have r := miss_comm.mp ((near_iff.mp h).resolve_left n)
  have f : near M i ∩ misses M z = (near M i).erase z := by
    ext j
    rw [mem_inter,mem_erase]
    refine ⟨fun p => ⟨(miss_iff.mp p.2).1,p.1⟩,?_⟩
    rintro ⟨d,u⟩
    refine ⟨u,?_⟩
    have q : wt M j = 6 := by
      have e := near_small B.full (by omega) u
      have l := B.left.rows j
      have t : wt M j ≠ 5 := fun r => d (B.uniqZ r v)
      omega
    have same := B.coherent _ w _ u q
    exact miss_comm.mp ((near_iff.mp (show z ∈ near M j from same ▸ h)).resolve_left d.symm)
  rw [f,card_erase_of_mem h,(B.zsix v r).2]

theorem two (v : wt M z = 5) : (atRow M z).card = 2 := by
  have h := countInc (atRow M z) (fun c => c) (misses M z) 1
    (fun _ e => B.overZ v e)
  rw [sum_const_nat (B.pastZ v),(B.zfacts v).2.2] at h
  omega

theorem degrees (i : Ix) : ((atRow M i).card : ℤ) + wt M i = 7 := by
  rcases B.left.rows i with h|h|h
  · rw [B.two h.1,h.1]; decide
  · rw [six_clique B.coherent h.1,card_singleton,h.1]; decide
  · rw [seven_clique B.full (ge_of_eq h.1),card_empty,h.1]; decide

theorem few : (cliques M).card ≤ 5 := by
  have h (s) (hs : s ∈ cliques M) : 4 ≤ s.card := by
    obtain ⟨i,w,rfl⟩ := clique_iff.mp hs
    exact B.sizes w
  have v := sum_le_sum h
  rw [total_cliques B.degrees B.count,sum_const,smul_eq_mul] at v
  omega

theorem impossible : False := by
  apply impossible_cliques B.good B.coherent _ B.degrees B.few
  intro i j ne u v
  have a := B.left.rows i
  have b := B.left.rows j
  exact ne (B.uniqZ (by omega) (by omega))
