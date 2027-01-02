import LeapsInBounds.Proofs.Rim.Partners

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


namespace CaseB
variable {M : Grid} {i j t z : Ix} (B : CaseB M)
include B

theorem sizes (u : wt M i = 6) : 4 ≤ (near M i).card ∧ (near M i).card ≤ 5 := by
  by_cases d : Duo M i
  · rw [(B.duo_data d).2];decide
  have a := B.misses_eq i
  have b := B.offset_range i
  have c := B.nonduo_hit u d
  rw [near_size]
  omega

theorem all_but (w : wt M z = 5) (u : Duo M i) (v : wt M j = 6) (y : hit M j = 3)
    (m : j ∈ near M i) : (near M i).erase z ⊆ near M j := by
  have d : j ≠ z := by intro c;rw [c] at v;omega
  have x : hit M z = 3 := by
    rcases B.z_types w with h|h
    · exact h.1
    · have := (B.duo_near w h.1 u m d).2
      omega
  obtain ⟨t,_,_,rest⟩ := B.one_more w x u
  have eq : j = t := by
    by_contra b
    have := rest _ (mem_erase.mpr ⟨d,m⟩) b
    omega
  intro k hk
  by_cases e : k = j
  · rw [e]; exact self_near _ _
  have b := rest k hk (by rw [← eq];exact e)
  have r := mem_of_mem_erase hk
  have l := near_small B.full (by have := u.1;omega) r
  have v := B.left.rows k
  have dk : Duo M k := ⟨by omega,b⟩
  exact near_comm.mp (B.duo_same u dk r ▸ m)

theorem from_duo (u : Duo M i) (v : wt M j = 6) (m : j ∈ near M i) :
    near M i = near M j := by
  by_cases d : Duo M j
  · exact B.duo_same u d m
  obtain ⟨z,w⟩ := B.existsZ
  have b := B.all_but w u v (B.nonduo_hit v d) m
  have a := B.znear w u
  have l := (B.duo_data u).2
  have h : 4 ≤ (near M j ∩ near M i).card := by
    have n := card_le_card (show (near M i).erase z ⊆ near M j ∩ near M i from
      subset_inter b (erase_subset _ _))
    rw [card_erase_of_mem a,l] at n
    exact n
  have r := (B.sizes v).2
  have q := card_sdiff_add_card_inter (near M j) (near M i)
  have x : 3 ≤ hit M z := by have := B.z_types w;omega
  have f := force_three B.good v u.1 (by omega) a x
  apply near_minimum B.good u.1 v
  · intro k hk
    have := B.min_near v k hk
    omega
  intro k hk
  by_cases e : k = z
  · rw [e];exact f
  exact b (mem_erase.mpr ⟨e,hk⟩)

theorem three_only (u : wt M i = 6) (none : ∀ j ∈ near M i, ¬Duo M j) :
    (near M i).card = 4 ∧ ∀ j ∈ near M i, 3 ≤ hit M j := by
  have l (j) (p : j ∈ near M i) : 3 ≤ hit M j := by
    have a := near_small B.full (by omega) p
    have v := B.left.rows j
    have d := none _ p
    unfold Duo at d
    omega
  have a := sum_le_sum l
  rw [near_load B.good u,B.right.count,sum_const,nsmul_eq_mul] at a
  have v := B.sizes u
  exact ⟨by omega,l⟩

theorem coherent : Coherent M := by
  intro i u j m v
  by_cases d : j = i
  · rw [d]
  by_cases a : ∃ k ∈ near M i, Duo M k
  · obtain ⟨k,h,t⟩ := a
    have q := B.from_duo t u (near_comm.mp h)
    rw [← q] at m ⊢
    exact B.from_duo t v m
  push Not at a
  have c : ∀ k ∈ near M j, ¬Duo M k := by
    intro k hk t
    have q := B.from_duo t v (near_comm.mp hk)
    have l := B.from_duo t u (q.symm ▸ near_comm.mp m)
    exact a k (l ▸ self_near _ _) t
  exact small_same B.good u v ((near_iff.mp m).resolve_left d)
    (B.three_only v c).2 (B.three_only u a).1 (B.three_only v c).1
