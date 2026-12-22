module

public import LeapsInBounds.Proofs.C1794.Regular

/-! Two different row positions meet in at most five points.
The proof uses a six-point subset of each of their intersection and
their common complement. This avoids a separate repeated-row case. -/
@[expose] public section
namespace C1794
open Finset

def occ (S : Matrix) (D : Finset Point) (r : Row) := (row S r ∩ D).card
def full (S : Matrix) (D : Finset Point) := univ.filter fun r => D ⊆ row S r

theorem full_iff {S : Matrix} {D : Finset Point} {r : Row} :
    r ∈ full S D ↔ D ⊆ row S r := by simp [full]

namespace Link
variable {S : Matrix} (h : Link S)
include h

theorem inc_sum (D : Finset Point) : ∑ r, occ S D r = D.card * 7 := by
  have a := cross univ D (row S) S (fun _ _ => row_iff)
  simp only [inter_univ,h.weight,sum_const,Nat.nsmul_eq_mul] at a
  exact a

theorem sub_sum (D : Finset Point) {i : Point} (hi : i ∈ D) :
    (∑ j ∈ D, multL S i j) ≤ 7 + (D.card - 1)*3 + 4 := by
  have a := sum_erase_add D (multL S i) hi
  rw [← a,show multL S i i = 7 by simp [multL,h.weight]]
  have b := h.budget (notMem_erase i D)
  simp_rw [h.pair_eq]
  rw [sum_add_distrib,sum_const,card_erase_of_mem hi,Nat.nsmul_eq_mul]
  omega

theorem six_sq {D : Finset Point} (d : D.card = 6) :
    ∑ r, occ S D r * occ S D r ≤ 156 := by
  have a (i : Point) (hi : i ∈ D) : ∑ r ∈ S i, occ S D r ≤ 26 := by
    have x := cross (S i) D (row S) S (fun _ _ => row_iff)
    have b := h.sub_sum D hi
    rw [d] at b
    unfold occ
    rw [x]
    simp_rw [inter_comm _ (S i)]
    exact b
  have b := sum_le_sum a
  rw [sum_const,d,Nat.nsmul_eq_mul] at b
  have e : (∑ i ∈ D, ∑ r ∈ S i, occ S D r) = ∑ r, occ S D r * occ S D r := by
    have t (i : Point) : ∑ r ∈ S i, occ S D r =
        ∑ r : Row, if i ∈ row S r then occ S D r else 0 := by
      simp_rw [row_iff]
      rw [← sum_filter]
      simp
    simp_rw [t]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,filter_mem_eq_inter,inter_comm]
    rfl
  rwa [← e]

theorem at_most_two {D : Finset Point} (d : D.card = 6) {r s : Row} (ne : r ≠ s)
    (r0 : occ S D r = 0) (s0 : occ S D s = 0) : (full S D).card ≤ 2 := by
  have est (t : Row) (_ : t ∈ univ) :
      (if t ∈ full S D then 20 else 0) + (if t ∈ ({r,s} : Col) then 2 else 0)
        + 3 * occ S D t ≤ occ S D t * occ S D t + 2 := by
    have yes (ht : t ∈ full S D) : occ S D t = 6 := by
      rw [occ,inter_eq_right.mpr (full_iff.mp ht),d]
    have no (ht : t ∈ ({r,s} : Col)) : occ S D t = 0 := by
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl <;> assumption
    by_cases a : t ∈ full S D
    · have e := yes a
      have b : t ∉ ({r,s} : Col) := by intro h'; have := no h'; omega
      rw [ite_eq_left a,ite_eq_right b,e]
    rw [ite_eq_right a]
    by_cases b : t ∈ ({r,s} : Col)
    · rw [ite_eq_left b,no b]
    rw [ite_eq_right b]
    by_cases k : 3 ≤ occ S D t
    · have := Nat.mul_le_mul_right (occ S D t) k
      omega
    have small : occ S D t = 0 ∨ occ S D t = 1 ∨ occ S D t = 2 := by omega
    rcases small with z|z|z <;> rw [z]
    decide
  have agg := sum_le_sum est
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
      ← mul_sum,h.inc_sum,d,filter_mem_eq_inter,filter_mem_eq_inter,univ_inter,univ_inter,
      sum_const,sum_const,sum_const,card_pair ne,card_univ,Fintype.card_fin] at agg
  simp only [Nat.nsmul_eq_mul] at agg
  have := h.six_sq d
  omega

theorem row_bound {r s : Row} (ne : r ≠ s) : (row S r ∩ row S s).card ≤ 5 := by
  by_contra bad
  obtain ⟨A,ha,na⟩ := exists_subset_card_eq
    (show 6 ≤ (row S r ∩ row S s).card by omega)
  have six : 6 ≤ (univ \ (row S r ∪ row S s)).card := by
    have m := card_union_add_card_inter (row S r) (row S s)
    rw [h.balance,h.balance] at m
    rw [card_univ_sdiff,Fintype.card_fin]
    omega
  obtain ⟨D,hd,nd⟩ := exists_subset_card_eq six
  have outside {i} (hi : i ∈ D) : i ∉ row S r ∧ i ∉ row S s :=
    not_or.mp (mt mem_union.mpr (mem_sdiff.mp (hd hi)).2)
  have r0 : occ S D r = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
    fun _ m => (outside (mem_inter.mp m).2).1 (mem_inter.mp m).1)
  have s0 : occ S D s = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
    fun _ m => (outside (mem_inter.mp m).2).2 (mem_inter.mp m).1)
  have bound := h.at_most_two nd ne r0 s0
  let cut := fun t => row S t \ D
  have cover : A ⊆ (full S D).biUnion cut := by
    intro i hi
    obtain ⟨j,hj,ij,count⟩ := h.tight_partner na hi
    have a := mem_inter.mp (ha hi)
    have b := mem_inter.mp (ha hj)
    have pair : ({r,s} : Col) ⊆ S i ∩ S j := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
      exact ⟨⟨row_iff.mp a.1,row_iff.mp b.1⟩,row_iff.mp a.2,row_iff.mp b.2⟩
    have card : ((S i ∩ S j) \ {r,s}).card = 1 := by
      rw [card_sdiff_of_subset pair,card_pair ne,show (S i ∩ S j).card = 3 from count]
    obtain ⟨t,eq⟩ := card_eq_one.mp card
    have ti : t ∈ S i := (mem_inter.mp (mem_sdiff.mp (eq.symm ▸ mem_singleton_self t :
          t ∈ (S i ∩ S j) \ {r,s})).1).1
    refine mem_biUnion.mpr ⟨t,full_iff.mpr ?_,mem_sdiff.mpr
      ⟨row_iff.mpr ti,fun m => (outside m).1 a.1⟩⟩
    intro k hk
    have off := outside hk
    have ik : i ≠ k := by rintro rfl; exact off.1 a.1
    have jk : j ≠ k := by rintro rfl; exact off.1 b.1
    obtain ⟨u,ui,uj,uk⟩ := h.triple i j k ij ik jk
    have on : u ∈ (S i ∩ S j) \ {r,s} := by
      refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨ui,uj⟩,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact off.1 (row_iff.mpr uk)
      · exact off.2 (row_iff.mpr uk)
    rw [eq,mem_singleton] at on
    exact row_iff.mpr (on ▸ uk)
  have size : ∀ t ∈ full S D, (cut t).card ≤ 2 := by
    intro t ht
    unfold cut
    rw [card_sdiff_of_subset (full_iff.mp ht),h.balance,nd]
  have le := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ size)
  omega

end Link
end C1794
