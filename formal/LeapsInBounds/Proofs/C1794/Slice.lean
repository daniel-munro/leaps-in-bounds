module
public import LeapsInBounds.Proofs.C1794.Cells

/-! Equality in the degree count when two private rows share four points. -/
@[expose] public section
namespace C1794.Five
open Finset
variable {C : Common} {X Y : PrivateRows} {i : Ordinary} {r : R}

theorem once_away (h : Pattern C X Y) : Disjoint (once C) (outside X) := by
  apply disjoint_left.mpr
  intro p hp m
  exact (mem_sdiff.mp m).2 (mem_union_left _ (mem_inter.mp (once_shared h.left hp)).1)

theorem outside_degree (h : Side C X) (off : i ∈ outside X) :
    3 ≤ (support C i).card := by
  have e : support X i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have m : i ∈ X x := (mem_filter.mp hx).2
    apply (mem_sdiff.mp off).2
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
    · exact mem_union_left _ m
    · exact mem_union_right _ m
  simpa [e] using h.minimum i

def flag (U : Set14) (i : Ordinary) : ℕ := if i ∈ U then 1 else 0
theorem flag_sum (U : Set14) : ∑ i, flag U i = U.card := by
  unfold flag
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← card_eq_sum_ones]

theorem low (h : Pattern C X Y) (i : Ordinary) (_ : i ∈ univ) :
    2 + flag (outside X) i ≤ (support C i).card + flag (once C) i := by
  have m := card_pos.mpr (h.seen i)
  by_cases off : i ∈ outside X
  · have := outside_degree h.left off
    simp only [flag,off,ite_true]
    omega
  simp only [flag,off,ite_false,once_iff]
  split <;> omega

structure Slice (C : Common) (X : PrivateRows) (r : R) : Prop where
  out : (outside X).card = 4
  singles : (once C).card = 2
  row : C r = once C ∪ outside X
  single : ∀ i ∈ once C, support C i = {r}
  two : ∀ i ∉ once C, ((support C i).erase r).card = 2

theorem slice_of_four (h : Pattern C X Y) (n : (shared X).card = 4) :
    ∃ r, Slice C X r := by
  have o : (outside X).card = 4 := (out_size h.left).trans n
  have m := sum_le_sum (low h)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
    flag_sum,flag_sum,total_common h,o] at m
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < (once C).card by omega)
  obtain ⟨r,ri⟩ := card_eq_one.mp (once_iff.mp mi)
  have first := once_row h.left ri
  have same (j : Ordinary) (mj : j ∈ once C) : support C j = {r} := by
    obtain ⟨s,sj⟩ := card_eq_one.mp (once_iff.mp mj)
    have eq : r = s := by
      by_contra ne
      have le := (card_le_card (subset_inter first (once_row h.left sj))).trans (h.overlap r s ne)
      omega
    rwa [eq]
  have sub : once C ∪ outside X ⊆ C r := union_subset (by
    intro j mj
    exact supp_iff.mp (by rw [same j mj]; simp)) first
  have size := card_union_of_disjoint (once_away h)
  have le := card_le_card sub
  rw [size,h.size] at le
  have count : (once C).card = 2 := by omega
  have eq : C r = once C ∪ outside X :=
    (eq_of_subset_of_card_le sub (by rw [h.size,size,count,o])).symm
  refine ⟨r,o,count,eq,same,?_⟩
  intro j mj
  have d := (sum_eq_sum_iff_of_le (low h)).mp (by
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
      flag_sum,flag_sum,total_common h,o,count]) j (mem_univ _)
  have mem : r ∈ support C j ↔ j ∈ outside X := by rw [supp_iff,eq,mem_union]; simp [mj]
  by_cases y : j ∈ outside X
  · rw [card_erase_of_mem (mem.mpr y)]
    simp [flag,y,mj] at d
    omega
  · rw [erase_eq_of_notMem (mt mem.mp y)]
    simpa [flag,y,mj] using d.symm

namespace Slice
variable (s : Slice C X r)
include s

omit s in
theorem w_size (h : Pattern C X Y) : (univ \ C r).card = 8 := by
  rw [card_univ_sdiff,Fintype.card_fin,h.size]

theorem single_in : once C ⊆ C r := by rw [s.row]; exact subset_union_left
theorem other_in : outside X ⊆ C r := by rw [s.row]; exact subset_union_right

theorem in_D {a : R} (ar : a ≠ r) (ha : i ∈ C a) : i ∉ once C := by
  intro mi
  have m := supp_iff.mpr ha
  rw [s.single i mi,mem_singleton] at m
  contradiction

theorem w_two (w : i ∈ univ \ C r) : (support C i).card = 2 := by
  have q := (mem_sdiff.mp w).2
  have d := s.two i (fun z => q (s.single_in z))
  rwa [erase_eq_of_notMem (mt supp_iff.mp q)] at d

theorem axis_pair {a b : R} (ar : a ≠ r) (br : b ≠ r) (ab : a ≠ b)
    (p : i ∈ C a ∩ C b) : (support C i).erase r = {a,b} := by
  obtain ⟨m,n⟩ := mem_inter.mp p
  have sub : ({a,b} : Finset R) ⊆ (support C i).erase r := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_erase,supp_iff]
    exact ⟨⟨ar,m⟩,br,n⟩
  exact (eq_of_subset_of_card_le sub (by rw [s.two i (s.in_D ar m),card_pair ab])).symm

end Slice
end C1794.Five
