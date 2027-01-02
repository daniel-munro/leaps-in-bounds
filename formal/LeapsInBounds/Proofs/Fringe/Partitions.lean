import LeapsInBounds.Proofs.Fringe.Meet

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


def regularTop (M : Grid) : Prop := ∀ j ∈ tall M, wt M j = 7

structure Good (M : Grid) : Prop where
  valid : Candidate M
  right : regularTop (flipBoard M)
  full : complete M
  dual : complete (flipBoard M)

variable {M : Grid} {i j x y : Ix}

theorem disj_miss {c} (e : j ∈ misses M i) (hi : c ∈ adj M i) : c ∉ adj M j := by
  intro hj
  have a := card_pos.mpr (show (adj M i ∩ adj M j).Nonempty from ⟨c,mem_inter.mpr ⟨hi,hj⟩⟩)
  rw [(miss_iff.mp e).2] at a
  omega

theorem missed_small (all : complete M) (e : j ∈ misses M i) : wt M j < 7 := by
  by_contra! tallj
  have u := miss_comm.mp e
  rw [all j (tall_iff.mpr tallj)] at u
  exact notMem_empty _ u

theorem near_small (all : complete M) (w : wt M i < 7) (e : j ∈ near M i) : wt M j < 7 := by
  rcases near_iff.mp e with rfl|h
  · exact w
  · exact missed_small all h

theorem on_misses (G : Good M) (i j : Ix) (hj : j ∈ tall (flipBoard M)) :
    (((misses M i).filter (fun y => j ∈ labels M y)).card : ℤ) =
    if j ∈ labels M i then 0 else 7 - wt M i := by
  have e : (misses M i).filter (fun y => j ∈ labels M y) =
      misses M i ∩ adj (flipBoard M) j := by
    ext k
    simp only [mem_filter,labels_iff,mem_inter,flip_mem,hj,and_true]
  rw [e]
  split
  · rename_i t
    have eq : misses M i ∩ adj (flipBoard M) j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨m,f⟩ := mem_inter.mp hx
      exact disj_miss m (label_adj t) (flip_mem.mp f)
    rw [eq,card_empty,Nat.cast_zero]
  · rename_i t
    have z := miss_balance G.valid (show j ∉ adj M i from
      fun h => t (labels_iff.mpr ⟨h,hj⟩))
    rw [G.dual _ hj,empty_inter,card_empty,zero_add] at z
    have s := G.right _ hj
    rw [← adj_wt] at s ⊢
    omega

theorem coverAt (G : Good M) (w : wt M i = 6) : partitionAt M i := by
  intro j hj
  have z := on_misses G i j hj
  rw [near,filter_insert]
  by_cases a : j ∈ labels M i
  · rw [ite_eq_left a,card_insert_of_notMem (by simp)]
    rw [w,ite_eq_left a] at z
    omega
  · rw [ite_eq_right a]
    rw [w,ite_eq_right a] at z
    omega

theorem missing_load (G : Good M) (i : Ix) :
    ∑ j ∈ misses M i, hit M j =
      (7-wt M i)*(pop (flipBoard M) - hit M i) := by
  have e := incidence (misses M i) (labels M) (tall (flipBoard M))
  have u (j : Ix) : labels M j ∩ tall (flipBoard M) = labels M j :=
    inter_eq_left.mpr label_high
  simp only [u] at e
  have v := congrArg (fun n : ℕ => (n : ℤ)) e
  simp only [Nat.cast_sum,labels_hit] at v
  rw [v,sum_congr rfl (on_misses G i)]
  have a : ∀ j, (if j ∈ labels M i then 0 else 7 - wt M i) =
      (7 - wt M i) - (if j ∈ labels M i then 7 - wt M i else 0) := by
    intro j; split <;> omega
  simp_rw [a]
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr label_high,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,labels_hit,tall_pop]
  ring

theorem near_load (G : Good M) (w : wt M i = 6) :
    ∑ j ∈ near M i, hit M j = pop (flipBoard M) := by
  rw [near,sum_insert (no_self _ _),missing_load G,w]
  ring

theorem part_disjoint (cov : partitionAt M i) (hx : x ∈ near M i) (hy : y ∈ near M i)
    (ne : x ≠ y) : Disjoint (labels M x) (labels M y) := by
  apply disjoint_left.mpr
  intro j a b
  exact ne (card_le_one.mp (le_of_eq (cov j (label_high a))) x (mem_filter.mpr ⟨hx,a⟩)
    y (mem_filter.mpr ⟨hy,b⟩))

theorem part_bound (H : Candidate M) (a : partitionAt M i) (b : partitionAt M j)
    (hx : x ∈ near M j) (miss : x ∉ near M i) :
    (labels M x).card ≤ (near M i \ near M j).card := by
  have eq (k) (hk : k ∈ labels M x) :
      ((near M i \ near M j).filter fun t => k ∈ labels M t).card = 1 := by
    have e : ((near M i \ near M j).filter fun t => k ∈ labels M t) =
        ((near M i).filter fun t => k ∈ labels M t) := by
      ext t
      simp only [mem_filter,mem_sdiff]
      refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
      intro h
      refine ⟨⟨h.1,?_⟩,h.2⟩
      intro u
      have ne : x ≠ t := fun w => miss (w.symm ▸ h.1)
      exact disjoint_left.mp (part_disjoint b hx u ne) hk h.2
    rw [e,a k (label_high hk)]
  have h := countInc (near M i \ near M j) (labels M) (labels M x) 1 eq
  rw [mul_one] at h
  rw [← h]
  calc
    _ ≤ ∑ _y ∈ near M i \ near M j, 1 :=
      sum_le_sum fun y hy => labels_le_one (i := y) (j := x) H
        (fun u => miss (u ▸ (mem_sdiff.mp hy).1))
    _ = _ := by simp

theorem same_parts (G : Good M) (a : wt M i = 6) (b : wt M j = 6)
    (minj : ∀ t ∈ near M j, 3 ≤ hit M t) (bound : (near M i \ near M j).card ≤ 2)
    (eq : (near M i).card = (near M j).card) : near M i = near M j := by
  symm
  apply eq_of_subset_of_card_le _ eq.le
  intro t ht
  by_contra bad
  have p := part_bound G.valid (coverAt G a) (coverAt G b) ht bad
  have q := minj t ht
  rw [← labels_hit] at q
  omega
