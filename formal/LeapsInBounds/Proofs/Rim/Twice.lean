import LeapsInBounds.Proofs.Rim.Duo

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


variable {M : Grid} {i j t z c : Ix}

theorem common4 (i j z t : Ix) (ij : i ≠ j) (zi : z ≠ i) (zj : z ≠ j)
    (ti : t ≠ i) (tj : t ≠ j) (tz : t ≠ z)
    (m : j ∈ near M i) (a : z ∈ near M i) (b : z ∈ near M j)
    (u : t ∈ near M i) (v : t ∈ near M j) : 4 ≤ (near M i ∩ near M j).card := by
  have p := near_comm.mp m
  have l : ({t,z,i,j} : IdxSet) ⊆ near M i ∩ near M j := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> simp [*]
  simpa [ij,zi,zj,ti,tj,tz] using card_le_card l

theorem extra {s : IdxSet} (n : 2 ≤ s.card) (i : Ix) : ∃ j ∈ s, j ≠ i := by
  have a : 0 < (s.erase i).card := by
    by_cases e : i ∈ s
    · rw [card_erase_of_mem e];omega
    rw [erase_eq_of_notMem e];omega
  obtain ⟨j,h⟩ := card_pos.mp a
  exact ⟨j,(mem_erase.mp h).2,(mem_erase.mp h).1⟩

namespace CaseB
variable (B : CaseB M)
include B

theorem znear (w : wt M z = 5) (u : Duo M i) : z ∈ near M i :=
  near_of_miss (miss_comm.mp (B.seesZ w u))

theorem distinctZ (w : wt M z = 5) (u : Duo M i) : z ≠ i :=
  (miss_iff.mp (B.seesZ w u)).1.symm

theorem twice (w : wt M z = 5) (x : hit M z = 4)
    (u : Duo M i) (a : c ∈ labels M i) :
    ∃ t, Duo M t ∧ c ∈ labels M t ∧ t ≠ i := by
  have n := on_misses B.good z c (label_high a)
  have no : c ∉ labels M z := fun h =>
    disj_miss (B.seesZ w u) (label_adj h) (label_adj a)
  rw [ite_eq_right no,w] at n
  obtain ⟨t,h,d⟩ := extra (s := (misses M z).filter fun y => c ∈ labels M y) (by omega) i
  obtain ⟨e,f⟩ := mem_filter.mp h
  exact ⟨t,B.all_duos w x e,f,d⟩

theorem duo_near (w : wt M z = 5) (x : hit M z = 4) (r : Duo M t)
    (o : i ∈ near M t) (f : i ≠ z) : Duo M i := by
  have l := near_small B.full (by have := r.1;omega) o
  have not5 : wt M i ≠ 5 := fun e => f (B.uniqZ e w)
  have wk : wt M i = 6 := by have := B.left.rows i; omega
  have zz := B.znear w r
  have tot := near_load B.good r.1
  rw [B.right.count] at tot
  have s := B.min_near r.1
  refine ⟨wk,all_equal 2 (f := hit M)
    (fun j h => s j (mem_of_mem_erase h)) ?_
    i (mem_erase.mpr ⟨f,o⟩ : i ∈ (near M t).erase z)⟩
  rw [sum_erase_eq_sub zz,tot,x,card_erase_of_mem zz,(B.duo_data r).2]
  decide

theorem opposite (w : wt M z = 5) (x : hit M z = 4)
    (u : Duo M i) (v : Duo M j) (r : Duo M t) (d : i ≠ j)
    (a : c ∈ labels M i) (b : c ∈ labels M j) :
    j ∈ near M t ↔ i ∉ near M t := by
  have p := coverAt B.good r.1
  constructor
  · intro m o
    exact disjoint_left.mp (part_disjoint p o m d) a b
  intro m
  let Y := (misses M z).filter (fun y => c ∈ labels M y)
  have h : c ∉ labels M z := fun e =>
    disj_miss (B.seesZ w u) (label_adj e) (label_adj a)
  have n := on_misses B.good z c (label_high a)
  rw [ite_eq_right h,w] at n
  have yc : Y.card = 2 := by unfold Y;omega
  have eq : ({i,j} : IdxSet) = Y := by
    apply eq_of_subset_of_card_le _ (by simp [d,yc])
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact mem_filter.mpr ⟨B.seesZ w u,a⟩
    · exact mem_filter.mpr ⟨B.seesZ w v,b⟩
  have q := p c (label_high a)
  obtain ⟨k,kn⟩ := card_pos.mp (show 0 < ((near M t).filter fun y =>
      c ∈ labels M y).card by rw [q];decide)
  obtain ⟨o,g⟩ := mem_filter.mp kn
  have f : k ≠ z := by rintro rfl; contradiction
  have du := B.duo_near w x r o f
  have yes : k ∈ Y := mem_filter.mpr ⟨B.seesZ w du,g⟩
  rw [← eq,mem_insert,mem_singleton] at yes
  rcases yes with rfl|rfl
  · contradiction
  · exact o
