import LeapsInBounds.Proofs.ZFortyClass

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

variable {M : Board 40} {i j k p a b c : I} {S T : Finset I}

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

theorem three (h : Full M) : ∃ i ∈ high M, ∃ a ∈ part M i (low (flipBoard M)),
    ∃ b ∈ part M i (low (flipBoard M)), ∃ c ∈ part M i (low (flipBoard M)),
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (high M).card by rw [high_count h];decide)
  have k := high_low h hi
  obtain ⟨a,b,c,u,v,w,e⟩ := card_eq_three.mp k
  refine ⟨i,hi,a,?_,b,?_,c,?_,u,v,w⟩ <;> rw [e] <;> simp

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
