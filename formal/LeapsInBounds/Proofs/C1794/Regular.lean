module

public import LeapsInBounds.Proofs.C1794.Link
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Local incidence identities in a link. Distinct point labels are
allowed to have the same column. -/
@[expose] public section
namespace C1794
open Finset
def multL (S : Matrix) (i j : Point) := (S i ∩ S j).card
def extra (S : Matrix) (i j : Point) := multL S i j - 3

theorem row_iff {S : Matrix} {r : Row} {i : Point} : i ∈ row S r ↔ r ∈ S i := by simp [row]
theorem mc (S : Matrix) (i j : Point) : multL S i j = multL S j i := by
  simp only [multL,inter_comm]

theorem cross {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (f : α → Finset β) (g : β → Finset α)
    (mem : ∀ i j, j ∈ f i ↔ i ∈ g j) :
    ∑ i ∈ A, (f i ∩ B).card = ∑ j ∈ B, (g j ∩ A).card := by
  have a (i : α) : f i ∩ B = B.filter (fun j => j ∈ f i) := by ext; simp [and_comm]
  have b (j : β) : g j ∩ A = A.filter (fun i => j ∈ f i) := by ext; simp [mem,and_comm]
  simp only [a,b,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

namespace Link
variable {S : Matrix} (h : Link S)
include h

theorem pair_eq (i j : Point) : multL S i j = 3 + extra S i j := by
  have le : 3 ≤ multL S i j := by
    by_cases e : i = j
    · simp [multL,e,h.weight]
    · exact h.pair i j e
  unfold extra
  omega

theorem total (i : Point) : ∑ j, multL S i j = 56 := by
  have a := cross univ (S i) S (row S) (fun _ _ => row_iff.symm)
  simp only [inter_univ,h.balance,sum_const,h.weight] at a
  simp_rw [mc S i]
  exact a

theorem excess (i : Point) : ∑ j ∈ univ.erase i, extra S i j = 4 := by
  have a := sum_erase_add univ (multL S i) (mem_univ i)
  rw [h.total,show multL S i i = 7 by simp [multL,h.weight]] at a
  simp_rw [h.pair_eq] at a
  rw [sum_add_distrib,sum_const,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at a
  omega

theorem budget {i : Point} {P : Finset Point} (ni : i ∉ P) :
    (∑ j ∈ P, extra S i j) ≤ 4 := by
  rw [← h.excess i]
  exact sum_le_sum_of_subset (by
    intro j hj
    exact mem_erase.mpr ⟨by rintro rfl; contradiction, mem_univ _⟩)

theorem tight_partner {D : Finset Point} (n : D.card = 6) {i : Point} (hi : i ∈ D) :
    ∃ j ∈ D, i ≠ j ∧ multL S i j = 3 := by
  by_contra no
  have lo : ∀ j ∈ D.erase i, 1 ≤ extra S i j := by
    intro j hj
    obtain ⟨ji,mem⟩ := mem_erase.mp hj
    have ne : multL S i j ≠ 3 := fun e => no ⟨j,mem,ji.symm,e⟩
    have := h.pair_eq i j
    omega
  have m := (sum_le_sum lo).trans (h.budget (notMem_erase i D))
  rw [sum_const,card_erase_of_mem hi,n] at m
  exact (by decide : ¬(6-1) • (1:ℕ) ≤ 4) m

theorem singleton_of_intermediate {i j : Point} (gt : 3 < multL S i j)
    (lt : multL S i j < 7) : i ∈ singles S := by
  apply single_iff.mpr
  intro k same
  by_contra ik
  have ij : i ≠ j := by rintro rfl; simp [multL,h.weight] at lt
  have kj : k ≠ j := by rintro rfl; simp [multL, same,h.weight] at lt
  have b := h.budget (show i ∉ ({k,j} : Finset Point) by simp [ik,ij])
  rw [sum_insert (by simpa using kj : k ∉ ({j} : Finset Point)),sum_singleton] at b
  have eq : extra S i k = 4 := by simp [extra,multL, same,h.weight]
  have := h.pair_eq i j
  omega

theorem equal_iff (i j : Point) : S i = S j ↔ multL S i j = 7 := by
  constructor
  · intro eq
    simp [multL,eq,h.weight]
  · intro eq
    have a : S i ∩ S j = S i := eq_of_subset_of_card_le inter_subset_left
      ((h.weight i).trans eq.symm).le
    have b : S i ∩ S j = S j := eq_of_subset_of_card_le inter_subset_right
      ((h.weight j).trans eq.symm).le
    exact a.symm.trans b

theorem marked (has : (singles S).Nonempty) :
    ∃ y ∈ singles S, ∃ z, 4 ≤ multL S y z ∧ multL S y z < 7 ∧
      ∀ i j, S i ≠ S j → multL S i j ≤ multL S y z := by
  obtain ⟨i,hi⟩ := has
  have ex : ∃ j, 3 < multL S i j ∧ multL S i j < 7 := by
    by_contra no
    have z : ∀ j ∈ univ.erase i, extra S i j = 0 := by
      intro j hj
      have ne : multL S i j ≠ 7 :=
        fun eq => (mem_erase.mp hj).1 ((single_iff.mp hi j ((h.equal_iff i j).mpr eq)).symm)
      have le : multL S i j ≤ 7 := (card_le_card inter_subset_left).trans (h.weight i).le
      have a : ¬(3 < multL S i j ∧ multL S i j < 7) := fun b => no ⟨j,b⟩
      have := h.pair_eq i j
      omega
    have m := h.excess i
    rw [sum_eq_zero z] at m
    exact (by decide : (0:ℕ) ≠ 4) m
  obtain ⟨j,gt,lt⟩ := ex
  let D := (univ : Finset (Point × Point)).filter fun p => multL S p.1 p.2 < 7
  have m : (i,j) ∈ D := mem_filter.mpr ⟨mem_univ _,lt⟩
  obtain ⟨⟨y,z⟩,mem,best⟩ := exists_max_image D (fun p => multL S p.1 p.2) ⟨_,m⟩
  have g : 3 < multL S y z := lt_of_lt_of_le gt (best _ m)
  have l : multL S y z < 7 := (mem_filter.mp mem).2
  refine ⟨y,h.singleton_of_intermediate g l,z,g,l,?_⟩
  intro u v ne
  have l' : multL S u v ≤ 7 := (card_le_card inter_subset_left).trans (h.weight u).le
  exact best (u,v) (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne l' (mt (h.equal_iff u v).mpr ne)⟩)

end Link
end C1794
