import LeapsInBounds.Proofs.ZNineClass

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 3900000
set_option maxRecDepth 45000

variable {M : Board 39} {i j k p a b c : I} {S T : Finset I}

theorem class_part (h : Full M) (hi : i ∈ high M) (lj : j ∈ low (flipBoard M)) :
    (part M i (classOf (flipBoard M) j)).card = 1 := by
  have r := sum_congr (s₁:=adj M i) rfl fun k _ => point (reverse h) j k
  rw [sum_add_distrib,sum_add_distrib,paths,sum_const,nsmul_eq_mul,mul_one,
    sum_ite_eq',sum_boole] at r
  simp_rw [high_reach h hi] at r
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq'] at r
  have a : (adj M i).card = 7 := high_deg.mp hi
  have b : (adj (flipBoard M) j).card = 6 := low_deg.mp lj
  have y : (adj M i).filter (fun k => k ∈ classOf (flipBoard M) j) =
      part M i (classOf (flipBoard M) j) := by ext; simp [part]
  rw [a,b,y,low_deg.mp lj] at r
  simp only [mem_adj] at r
  have f : flipBoard M j i = M i j := rfl
  simp only [f] at r
  split_ifs at r <;> omega

theorem same_class (h : Full M) (hi : i ∈ high M) (lj : j ∈ low (flipBoard M))
    (x : k ∈ adj M i) (a : k ∈ classOf (flipBoard M) j)
    (y : p ∈ adj M i) (b : p ∈ classOf (flipBoard M) j) : k = p := by
  have q := class_part h hi lj
  obtain ⟨u,hu⟩ := card_eq_one.mp q
  have m : k ∈ part M i (classOf (flipBoard M) j) := mem_inter.mpr ⟨x,a⟩
  have n : p ∈ part M i (classOf (flipBoard M) j) := mem_inter.mpr ⟨y,b⟩
  rw [hu,mem_singleton] at m n
  exact m.trans n.symm

theorem common_unique (h : Full M) (w : i ≠ k)
    (xa : a ∈ adj M i) (ya : a ∈ adj M k) (xb : b ∈ adj M i) (yb : b ∈ adj M k) :
    a = b := by
  have q := common h w
  exact card_le_one.mp q a (mem_filter.mpr ⟨xa,mem_adj.mp ya⟩) b (mem_filter.mpr ⟨xb,mem_adj.mp yb⟩)

theorem disjoint_columns (h : Full M) (hi : i ∈ high M)
    (al : a ∈ part M i (low (flipBoard M))) (bb : b ∈ part M i (low (flipBoard M)))
    (ne : a ≠ b) (ja : j ∈ classOf (flipBoard M) a) (jb : j ∈ classOf (flipBoard M) b) :
    False := by
  have lj := class_low (reverse h) (mem_inter.mp al).2 ja
  exact ne (same_class h hi lj (mem_inter.mp al).1 (symm.mp ja) (mem_inter.mp bb).1 (symm.mp jb))

theorem four (h : Full M) : ∃ i ∈ high M, ∃ a ∈ part M i (low (flipBoard M)),
    ∃ b ∈ part M i (low (flipBoard M)), ∃ c ∈ part M i (low (flipBoard M)),
    ∃ d ∈ part M i (low (flipBoard M)),
    (classOf (flipBoard M) a).card ≤ 4 ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (high M).card by rw [high_count h];decide)
  let S := part M i (low (flipBoard M))
  have k : S.card = 4 := high_low h hi
  have dis : (S : Set I).PairwiseDisjoint (classOf (flipBoard M)) := by
    intro a ma b mb ne
    exact disjoint_left.mpr (fun _ ha hb => disjoint_columns h hi ma mb ne ha hb)
  have bd := card_le_card (show S.biUnion (classOf (flipBoard M)) ⊆ low (flipBoard M) from
    biUnion_subset.mpr (fun _ hp => class_low (reverse h) (mem_inter.mp hp).2))
  rw [card_biUnion dis,low_count (reverse h)] at bd
  have u : ∃ a ∈ S, (classOf (flipBoard M) a).card ≤ 4 := by
    by_contra! all
    have e := sum_le_sum (s:=S) (f:=fun _ => 5)
      (g:=fun v => (classOf (flipBoard M) v).card) (fun v hv => all v hv)
    rw [sum_const,nsmul_eq_mul,k] at e
    omega
  obtain ⟨a,ma,sz⟩ := u
  obtain ⟨b,c,d,bc,bb,cc,e⟩ := card_eq_three.mp (show (S.erase a).card=3 by
    rw [card_erase_of_mem ma,k])
  obtain ⟨ba,mb⟩ := mem_erase.mp (show b ∈ S.erase a from by rw [e];simp)
  obtain ⟨ca,mc⟩ := mem_erase.mp (show c ∈ S.erase a from by rw [e];simp)
  obtain ⟨da,md⟩ := mem_erase.mp (show d ∈ S.erase a from by rw [e];simp)
  exact ⟨i,hi,a,ma,b,mb,c,mc,d,md,sz,Ne.symm ba,Ne.symm ca,Ne.symm da,bc,bb,cc⟩

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
