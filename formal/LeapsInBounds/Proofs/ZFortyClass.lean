import LeapsInBounds.Proofs.ZFortySplit

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

variable {M : Board 40} {i j k p a b c : I} {S T : Finset I}

def meet (M : Board 40) (i k : I) : ℤ := ↑(adj M i ∩ adj M k).card

def classOf (M : Board 40) (i : I) := univ.filter fun k => k = i ∨ meet M i k = 0

@[simp] theorem class_mem : k ∈ classOf M i ↔ k=i ∨ meet M i k = 0 := by simp [classOf]

theorem diagonal (M : Board 40) (i : I) : meet M i i = deg M i := by
  rw [meet,inter_self];rfl

theorem comm (M : Board 40) (i k : I) : meet M i k = meet M k i := by
  unfold meet
  rw [inter_comm]

theorem symm : k ∈ classOf M i ↔ i ∈ classOf M k := by
  rw [class_mem,class_mem,comm,eq_comm (a:=k)]

theorem here (i : I) (M : Board 40) : i ∈ classOf M i := class_mem.mpr (.inl rfl)

theorem adjacent (x : j ∈ adj M i) (y : j ∈ adj M k) : meet M i k ≠ 0 := by
  unfold meet
  have : 0 < (adj M i ∩ adj M k).card := card_pos.mpr ⟨j,mem_inter.mpr ⟨x,y⟩⟩
  omega

theorem separate (h : Full M) (a : k ≠ i) : meet M i k ≤ 1 := by
  have r : adj M i ∩ adj M k = (adj M i).filter fun j => M k j = true := by
    ext; simp [mem_adj]
  rw [meet,r]
  exact_mod_cast common h (Ne.symm a)

theorem count_meet (M : Board 40) (i k : I) :
    meet M i k = ∑ j ∈ adj M i, if M k j = true then (1:ℤ) else 0 := by
  rw [sum_boole,meet]
  congr 2
  ext; simp [mem_adj]

theorem paths (M : Board 40) (i j : I) :
    ∑ k ∈ adj M i, meet (flipBoard M) j k =
    ∑ p ∈ adj (flipBoard M) j, meet M i p := by
  simp_rw [count_meet]
  rw [sum_comm]
  rfl

theorem reach (h : Full M) (i : I) :
    ∑ k, meet M i k = 6*deg M i + rise M i := by
  simp_rw [count_meet]
  rw [sum_comm]
  have a (j : I) :
      (∑ k, if M k j = true then (1:ℤ) else 0) = (deg (flipBoard M) j:ℤ) := by
    rw [sum_boole];rfl
  simp_rw [a]
  have b := contact h i
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at b
  unfold deg at *
  linarith

theorem point (h : Full M) (i k : I) :
    meet M i k + (if k ∈ classOf M i then (1:ℤ) else 0) =
      1 + if k=i then (deg M i:ℤ) else 0 := by
  by_cases a : k=i
  · subst k
    rw [ite_eq_left (here i M),ite_eq_left rfl,diagonal]
    ring
  have b := separate h a
  have c : 0 ≤ meet M i k := Int.natCast_nonneg _
  by_cases t : k ∈ classOf M i
  · have := (class_mem.mp t).resolve_left a
    rw [ite_eq_left t,ite_eq_right a]
    omega
  · have u : meet M i k ≠ 0 := fun r => t (class_mem.mpr (.inr r))
    rw [ite_eq_right t,ite_eq_right a]
    omega

theorem count_class (h : Full M) (i : I) :
    (↑(classOf M i).card:ℤ) + 5 * deg M i + rise M i = 40 := by
  have u := sum_congr (s₁:=(univ:Finset I)) rfl fun k _ => point h i k
  rw [sum_add_distrib,sum_add_distrib,reach h,sum_boole,sum_const,nsmul_eq_mul,
     card_univ,Fintype.card_fin,mul_one,sum_ite_eq',ite_eq_left (mem_univ _)] at u
  have k : univ.filter (fun x => x ∈ classOf M i) = classOf M i := by ext; simp
  rw [k] at u
  omega

theorem low_class (h : Full M) (x : i ∈ low M) : (classOf M i).card = 5 := by
  have u := count_class h i
  have v := rise_line h i
  rw [low_deg.mp x] at u v
  omega

theorem solo (h : Full M) (x : i ∈ high M) : classOf M i = {i} := by
  have u := count_class h i
  have v := rise_line h i
  rw [high_deg.mp x] at u v
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (here i M))
    (by rw [card_singleton];omega)).symm

theorem class_low (h : Full M) (x : i ∈ low M) : classOf M i ⊆ low M := by
  intro j y
  apply (low_iff h).mpr
  intro z
  have p := symm.mp y
  rw [solo h z,mem_singleton] at p
  exact (low_iff h).mp x (p.symm ▸ z)

theorem high_reach (h : Full M) (x : i ∈ high M) (k : I) :
    meet M i k = 1 + if k=i then (6:ℤ) else 0 := by
  have w := point h i k
  simp only [solo h x,mem_singleton,high_deg.mp x] at w
  split_ifs at * <;> omega

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
