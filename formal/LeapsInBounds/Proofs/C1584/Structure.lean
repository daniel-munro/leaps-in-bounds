module

public import LeapsInBounds.Proofs.C1584.Links
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs

@[expose] public section
open Finset LeapsInBounds.CoveringDesign
namespace C1584

theorem mult_comm (B : Design) (x y : Label) : mult B x y = mult B y x := by
  unfold mult
  rw [Finset.pair_comm]

theorem mult_self (B : Design) (i : Label) : mult B i i = degree B i := by
  simp [mult,degree]

/-- Including the diagonal gives eight partners per row. -/
theorem mult_total {B : Design} (h : IsCovering 15 8 4 B) (i : Label) :
    ∑ j, mult B j i = degree B i * 8 := by
  change (∑ j, (through B (insert j {i})).card) = _
  rw [countExtension]
  simp only [inter_univ]
  have row : ∀ b ∈ through B {i}, b.card = 8 := fun b hb => h.1 b (mem_filter.mp hb).1
  rw [sum_congr rfl row]
  simp [degree]

def Pivot (B : Design) : Prop :=
  ∃ x y : Label, x ≠ y ∧ degree B x = 15 ∧ degree B y = 15 ∧ mult B x y = 7

/-- The points of least possible degree. -/
def minima (B : Design) : Block := univ.filter (fun i => degree B i = 15)

@[simp] theorem mem_minima {B : Design} {i : Label} : i ∈ minima B ↔ degree B i = 15 := by
  simp [minima]

theorem manyMinima {B : Design} (h : IsCovering 15 8 4 B) (size : B.card = 29) :
    8 ≤ (minima B).card := by
  have low := sum_congr (s₁:=minima B) rfl
    (fun i hi => (mem_minima.mp hi : degree B i = 15))
  have high : ∀ i ∈ univ \ minima B, 16 ≤ degree B i := by
    intro i hi
    have ne := mt mem_minima.mpr (mem_sdiff.mp hi).2
    have := atLeast15 h i
    omega
  have le := sum_le_sum high
  have total := sum_sdiff (f:=degree B) (subset_univ (minima B))
  rw [sum_const, smul_eq_mul] at low
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin] at le
  rw [totalDegree h, size, low] at total
  omega

/-- The two alternatives in Section 1. When there is no sevenfold pair
among minima, all seven units of excess at each minimum are forced. -/
structure Eight (B : Design) (M : Block) : Prop where
  count : M.card = 8
  low : ∀ i ∈ M, degree B i = 15
  inside : ∀ i ∈ M, ∀ j ∈ M.erase i, mult B j i = 8
  outside : ∀ i ∈ M, ∀ j ∈ univ \ M, mult B j i = 7

theorem splitCases {B : Design} (h : IsCovering 15 8 4 B) (size : B.card = 29) :
    Pivot B ∨ Eight B (minima B) := by
  by_cases bad : Pivot B
  · exact .inl bad
  right
  let M := minima B
  have many : 8 ≤ M.card := manyMinima h size
  have low : ∀ i ∈ M, degree B i = 15 := fun _ hi => mem_minima.mp hi
  have row (i : Label) (hi : i ∈ M) :
      M.card = 8 ∧ (∀ j ∈ M.erase i, mult B j i = 8) ∧
      (∀ j ∈ univ \ M, mult B j i = 7) := by
    have a : ∀ j ∈ M.erase i, 8 ≤ mult B j i := by
      intro j hj
      obtain ⟨ji,mem⟩ := mem_erase.mp hj
      have le : 7 ≤ mult B j i := pairs h _ (card_pair ji)
      have ne : mult B j i ≠ 7 := fun eq => bad ⟨j,i,ji,low j mem,low i hi,eq⟩
      omega
    have b : ∀ j ∈ univ \ M, 7 ≤ mult B j i := by
      intro j hj
      have ji : j ≠ i := fun eq => (mem_sdiff.mp hj).2 (eq.symm ▸ hi)
      exact pairs h _ (card_pair ji)
    have inside := sum_erase_add M (fun j => mult B j i) hi
    have total := sum_sdiff (f:=fun j => mult B j i) (subset_univ M)
    rw [mult_self,low i hi] at inside
    rw [mult_total h,low i hi] at total
    have ea : (∑ _j ∈ M.erase i, (8:ℕ)) = (M.card-1)*8 := by
      rw [sum_const,smul_eq_mul,card_erase_of_mem hi]
    have eb : (∑ _j ∈ univ \ M, (7:ℕ)) = (15-M.card)*7 := by
      rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have la := sum_le_sum a
    have lb := sum_le_sum b
    refine ⟨by omega, fun j hj => ((sum_eq_sum_iff_of_le a).mp ?_ j hj).symm,
      fun j hj => ((sum_eq_sum_iff_of_le b).mp ?_ j hj).symm⟩ <;> omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < M.card by omega)
  exact ⟨(row x hx).1,low,fun i hi => (row i hi).2.1,fun i hi => (row i hi).2.2⟩

end C1584
