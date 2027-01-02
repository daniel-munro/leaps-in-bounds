import LeapsInBounds.Proofs.ZPivot

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}

def miss (p : I → F) (D : F) (j : I) := (pen p D j).card
def inside (p : I → F) (D A : F) := D.filter fun x => p x ⊆ A
def load (p : I → F) (D A : F) := ∑ x ∈ D, (p x ∩ A).card
def tax (b : ℕ) : ℕ := (b - 3)*(b - 4)+(3 - b)*(4 - b)
def credit (p : I → F) (D : F) (j : I) : ℤ :=
  ∑ x ∈ pen p D j, (4 - ((p x).card:ℤ))

structure Panel (p : I → F) (D P : F) : Prop where
  rows : D.card = 17
  width : P.card = 13
  sub : ∀ x ∈ D, p x ⊆ P
  count : ∑ x ∈ D, (p x).card = 63
  costs : ∑ x ∈ D, tax (p x).card ≤ 8
  max : ∀ x ∈ D, (p x).card ≤ 6
  freq : ∀ j ∈ P, 2 ≤ miss p D j ∧ miss p D j ≤ 6
  weak : ∀ j ∈ P, (∀ x ∈ D, j ∈ p x → 4 ≤ (p x).card) → miss p D j = 6
  outside : ∀ A ⊆ P, load p D A ≤ 5 * A.card + 6
  tight : ∀ A ⊆ P, A.card ≤ 8 → (inside p D A).card ≤ 3

theorem complete (cl : clear M 5 univ univ) (hi : deg M i = 13)
    (h : A ⊆ adj M i) (le : A.card ≤ 8) :
    (inside (holes M i) (rest i) A).card ≤ 3 := by
  by_contra! bad
  obtain ⟨Y,sub,len⟩ := exists_subset_card_eq
    (show 5 ≤ (adj M i \ A).card by
      rw [card_sdiff_of_subset h]
      change (adj M i).card = 13 at hi
      omega)
  obtain ⟨X,small,n⟩ := exists_subset_card_eq (show 4 ≤ (inside (holes M i) (rest i) A).card from bad)
  have absent : i ∉ X := fun hx => (mem_erase.mp (mem_filter.mp (small hx)).1).1 rfl
  apply cl (insert i X) (subset_univ _) Y (subset_univ _) (by rw [card_insert_of_notMem absent,n]) len
  intro x hx j hj
  obtain ⟨a,b⟩ := mem_sdiff.mp (sub hj)
  apply mem_adj.mp
  rcases mem_insert.mp hx with rfl|hx
  · exact a
  by_contra no
  exact b ((mem_filter.mp (small hx)).2 (mem_sdiff.mpr ⟨a,no⟩))

theorem load_as (p : I → F) (D A : F) :
    load p D A = ∑ j ∈ A, miss p D j := incidence p D A

theorem miss_eq (hj : j ∈ adj M i) :
    miss (holes M i) (rest i) j + deg (flipBoard M) j = 18 := by
  have e : pen (holes M i) (rest i) j = univ \ adj (flipBoard M) j := by
    ext x
    simp only [mem_pen,rest,mem_erase,mem_univ,and_true,holes,mem_sdiff,hj,true_and,
      mem_adj,flipBoard]
    exact and_iff_right_of_imp (by rintro h rfl; exact h (mem_adj.mp hj))
  rw [miss,e,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have m := deg_max (flipBoard M) j
  unfold deg at *
  omega

theorem hole_max (h : ∀ x, 12 ≤ deg M x) (i x : I) : (holes M i x).card ≤ 6 := by
  have s : holes M i x ⊆ univ \ adj M x := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  have e := card_le_card s
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at e
  have := h x
  unfold deg at *
  omega

theorem sum_holes (hi : deg M i = 13) (si : S M i = 2)
    (h : ∀ j, 12 ≤ deg (flipBoard M) j) :
    ∑ x ∈ rest i, (holes M i x).card = 63 := by
  have total : ∑ x ∈ rest i, common M i x = 158 := by
    rw [common_sum M i h]
    have g : ∀ j, ((deg (flipBoard M) j:ℤ)-1) = 12+a (deg (flipBoard M) j) := by
      intro j
      unfold a
      omega
    unfold S at si
    simp only [g,sum_add_distrib,sum_const,nsmul_eq_mul,
      ← show deg M i = (adj M i).card from rfl,hi,si]
    norm_num
  have e := sum_congr (s₁:=rest i) rfl (fun x _ => hole_count M i x)
  rw [sum_add_distrib,total,hi,sum_const,nsmul_eq_mul,rest_card,←Nat.cast_sum] at e
  omega

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
