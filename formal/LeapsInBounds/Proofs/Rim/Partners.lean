import LeapsInBounds.Proofs.Rim.Twice

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


namespace CaseB
variable {M : Grid} {i j t z : Ix} (B : CaseB M)
include B

theorem top_pair (w : wt M z = 5) (x : hit M z = 4)
    (u : Duo M i) (v : Duo M j) (d : j ≠ i) (m : j ∈ near M i) :
    4 ≤ (near M i ∩ near M j).card := by
  have n := labels_hit M i
  have f := u.2
  obtain ⟨c,a⟩ := card_pos.mp (show 0 < (labels M i).card by omega)
  obtain ⟨k,g,h,ne⟩ := B.twice w x u a
  have b := labels_le_one B.valid ne
  have n' := labels_hit M k
  have l := g.2
  have sub : ¬labels M k ⊆ labels M i := by
    intro o; rw [inter_eq_left.mpr o] at b;omega
  obtain ⟨q,o,p⟩ := not_subset.mp sub
  obtain ⟨t,gt,y,tk⟩ := B.twice w x g o
  have ti : t ≠ i := by rintro rfl; contradiction
  have twin (s) (r : Duo M s) (a' : i ∈ near M s) : t ∈ near M s :=
    (B.opposite w x g gt r tk.symm o y).mpr fun e =>
      (B.opposite w x u g r ne.symm a h).mp e a'
  have r := twin _ u (self_near _ _)
  have s := twin _ v (near_comm.mp m)
  by_cases bad : t = j
  · have sw (s) (r' : Duo M s) : t ∈ near M s ↔ i ∈ near M s := by
      rw [B.opposite w x g gt r' tk.symm o y,B.opposite w x u g r' ne.symm a h]
      simp
    have h1 : near M i = near M t := by
      ext s'
      rw [near_comm,near_comm (i := t)]
      by_cases ez : z = s'
      · rw [← ez]
        exact iff_of_true (near_comm.mp (B.znear w u)) (near_comm.mp (B.znear w gt))
      have prop (y) (gy : Duo M y) (hs : s' ∈ near M y) : Duo M s' :=
        B.duo_near w x gy hs (Ne.symm ez)
      constructor
      · intro a
        exact (sw _ (prop _ u (near_comm.mp a))).mpr a
      · intro a
        exact (sw _ (prop _ gt (near_comm.mp a))).mp a
    rw [← bad,← h1,inter_self,(B.duo_data u).2]
    decide
  exact common4 i j z t d.symm (B.distinctZ w u) (B.distinctZ w v)
      ti bad (B.distinctZ w gt).symm m (B.znear w u) (B.znear w v) r s

theorem one_more (w : wt M z = 5) (x : hit M z = 3)
    (u : Duo M i) :
    ∃ t ∈ (near M i).erase z, hit M t = 3 ∧
      ∀ j ∈ (near M i).erase z, j ≠ t → hit M j = 2 := by
  have a := B.znear w u
  have s := (B.duo_data u).2
  have l := near_load B.good u.1
  have e : ∑ j ∈ (near M i).erase z, -hit M j =
      (((near M i).erase z).card : ℤ)*(-2) - 1 := by
    rw [sum_neg_distrib,sum_erase_eq_sub a,l,B.right.count,x,card_erase_of_mem a,s]
    decide
  obtain ⟨t,ht,y,v⟩ := almost (-2) (f := fun j => -hit M j)
    (fun j hj => by have := B.min_near u.1 j (mem_of_mem_erase hj); omega) e
  exact ⟨t,ht,by omega,fun j hj ne => by have := v _ hj ne; omega⟩

theorem bottom_pair (w : wt M z = 5) (x : hit M z = 3)
    (u : Duo M i) (v : Duo M j) (d : j ≠ i) (m : j ∈ near M i) :
    4 ≤ (near M i ∩ near M j).card := by
  have a := B.znear w u
  have b := B.znear w v
  have zi := B.distinctZ w u
  have zj := B.distinctZ w v
  have e := (near_iff.mp m).resolve_left d
  have p := meet_three (miss_comm.mp e) b a zj zi
  obtain ⟨t,h,y,_⟩ := B.one_more w x u
  have dt := (mem_erase.mp h).1
  have q := mem_of_mem_erase h
  have g := card_sdiff_add_card_inter (near M j) (near M i)
  have s := (B.duo_data v).2
  have l := force_three B.good v.1 u.1 (by omega) q (ge_of_eq y)
  have ti : t ≠ i := by intro e;rw [e,u.2] at y; contradiction
  have tj : t ≠ j := by intro e;rw [e,v.2] at y; contradiction
  exact common4 i j z t d.symm zi zj ti tj dt m a b q l

theorem duo_same (u : Duo M i) (v : Duo M j) (m : j ∈ near M i) :
    near M i = near M j := by
  by_cases d : j = i
  · rw [d]
  obtain ⟨z,w⟩ := B.existsZ
  have e : 4 ≤ (near M i ∩ near M j).card := by
    rcases B.z_types w with x|x
    · exact B.bottom_pair w x.1 u v d m
    · exact B.top_pair w x.1 u v d m
  have q := card_sdiff_add_card_inter (near M i) (near M j)
  have n := (B.duo_data u).2
  have l := (B.duo_data v).2
  exact equal_parts B.good u.1 v.1 (B.min_near v.1) (by omega) (n.trans l.symm)
