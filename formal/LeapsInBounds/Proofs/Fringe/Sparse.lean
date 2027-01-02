import LeapsInBounds.Proofs.Fringe.Fifteen

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


variable {M : Grid} {i j k t : Ix}

theorem nonheavy_through (p : i ∈ tall (flipBoard M)) :
    ((((univ \ tall M).filter fun a => i ∈ labels M a).card : ℤ)) =
       wt (flipBoard M) i - hit (flipBoard M) i := by
  have eq : (univ \ tall M).filter (fun a => i ∈ labels M a) =
      adj (flipBoard M) i \ labels (flipBoard M) i := by
    ext a
    simp only [mem_filter,mem_sdiff,mem_univ,true_and,labels_iff,p,and_true]
    change (a ∉ tall M ∧ i ∈ adj M a) ↔
      a ∈ adj (flipBoard M) i ∧ ¬ (a ∈ adj (flipBoard M) i ∧ a ∈ tall M)
    rw [flip_mem]
    tauto
  have n := card_sdiff_add_card_eq_card (show labels (flipBoard M) i ⊆
    adj (flipBoard M) i from label_adj)
  rw [eq,← adj_wt,← labels_hit]
  omega

theorem sparse_parts (G : Good M) (w : wt M i = 6)
    (t0 : t ∉ near M i) (S : IdxSet) (incl : S ⊆ near M i)
    (avoid : ∀ j ∈ S, Disjoint (labels M j) (labels M t)) :
    (labels M t).card + S.card ≤ (near M i).card := by
  have sub (a) (ha : a ∈ labels M t) :
      ((near M i \ S).filter fun z => a ∈ labels M z).card = 1 := by
    have eq : (near M i \ S).filter (fun z => a ∈ labels M z) =
        (near M i).filter (fun z => a ∈ labels M z) := by
      ext z
      simp only [mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun r =>
        disjoint_left.mp (avoid _ r) h.2 ha⟩,h.2⟩⟩
    rw [eq,coverAt G w a (label_high ha)]
  have e := countInc (near M i \ S) (labels M) (labels M t) 1 sub
  have b := sum_le_card_nsmul (near M i \ S) (fun z => (labels M z ∩ labels M t).card) 1
    (fun z hz => labels_le_one G.valid (fun c => t0 (c ▸ (mem_sdiff.mp hz).1)))
  rw [e,smul_eq_mul,mul_one,mul_one] at b
  rw [← card_sdiff_add_card_eq_card incl]
  omega

namespace CaseA
variable (A : CaseA M)
include A

theorem empty_cap (w : wt M i = 6) (x : hit M i = 3)
    (D : IdxSet) (d : D ⊆ univ \ tall M)
    (a : ∀ t ∈ D, Disjoint (labels M i) (labels M t)) :
    D.card ≤ 10 := by
  have q : (univ \ tall M).card = 23 := by
    have p := tall_pop M
    rw [A.left.count] at p
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have b : (labels M i).card = 3 := by
    have := labels_hit M i
    omega
  have num (j) (hj : j ∈ labels M i) :
      (((univ \ tall M).filter fun z => j ∈ labels M z).card) = 5 := by
    have u := label_high hj
    have e := nonheavy_through u
    rw [A.right.top _ u,A.flip.tall_two u] at e
    omega
  let f := fun t => (labels M t ∩ labels M i).card
  have total : ∑ z ∈ univ \ tall M, f z = 15 := by
    unfold f
    rw [countInc _ _ _ _ num,b]
  have zeros (t) (ht : t ∈ D) : f t = 0 := by
    unfold f
    rw [disjoint_iff_inter_eq_empty.mp (a t ht).symm,card_empty]
  have n : i ∉ D := by
    intro p
    have u := zeros i p
    unfold f at u
    rw [inter_self,b] at u
    contradiction
  have yes : i ∈ univ \ tall M := mem_sdiff.mpr
    ⟨mem_univ _,fun e => by have := tall_iff.mp e; omega⟩
  have m := insert_subset yes d
  have v := sum_sdiff (f := f) m
  have e : f i = 3 := by unfold f;rw [inter_self,b]
  rw [total,sum_insert n,e,sum_const_nat zeros,mul_zero] at v
  have h := sum_le_card_nsmul ((univ \ tall M) \ insert i D) f 1 (fun t ht =>
    labels_le_one A.valid (fun z => (mem_sdiff.mp ht).2 (mem_insert.mpr (.inl z))))
  rw [smul_eq_mul,mul_one,card_sdiff_of_subset m,q,card_insert_of_notMem n] at h
  change ((univ \ tall M) \ insert i D).sum f + 3 = 15 at v
  omega

theorem two_step (w : wt M i = 6) (x : hit M i = 3)
    (m : j ∈ misses M i) (n : k ∈ misses M i) (ne : j ≠ k)
    (u : t ∈ near M j) (v : t ∈ near M k) (ti : t ≠ i) :
    t ∈ near M i := by
  by_contra bad
  have p := near_of_miss m
  have r := near_of_miss n
  have c := coverAt A.good (A.six w p)
  have e := coverAt A.good (A.six w r)
  have tj : j ≠ t := by rintro rfl; contradiction
  have tk : k ≠ t := by rintro rfl; contradiction
  have sub : ({i,j,k} : IdxSet) ⊆ near M i := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [*]
  have none (z) (hz : z ∈ ({i,j,k} : IdxSet)) : Disjoint (labels M z) (labels M t) := by
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact part_disjoint c (near_comm.mp p) u ti.symm
    · exact part_disjoint c (self_near _ _) u tj
    · exact part_disjoint e (self_near _ _) v tk
  have g := sparse_parts A.good w bad _ sub none
  have lt := A.top3 (A.six w p) (A.top3 w x p) u
  rw [← labels_hit] at lt
  have zi := (miss_iff.mp m).1.symm
  have zk := (miss_iff.mp n).1.symm
  simp only [A.big w x,card_insert_of_notMem (show i ∉ ({j,k} : IdxSet) by simp [zi,zk]),
    card_insert_of_notMem (show j ∉ ({k} : IdxSet) by simp [ne]),card_singleton] at g
  omega
