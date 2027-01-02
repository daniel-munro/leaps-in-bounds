module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
public import Mathlib.Tactic

@[expose] public section

/-!
# Second neighborhoods in a four-regular graph of girth at least five
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure FourReg (G : Matrix ι ι ℤ) : Prop where
  symm : ∀ i j, G i j = G j i
  loop : ∀ i, G i i = 0
  bin : ∀ i j, G i j = 0 ∨ G i j = 1
  four : ∀ i, ∑ j, G i j = 4
  tri : ∀ i j k, G i j = 1 → G i k = 1 → G j k = 0
  sq : ∀ i j k l, i ≠ j → k ≠ l → G i k = 1 → G j k = 1 →
    G i l = 1 → G j l = 1 → False

namespace FourReg

variable {G : Matrix ι ι ℤ} (u : FourReg G)
include u

theorem second (x y : ι) : (G ^ 2) x y = ∑ z, G x z * G y z := by
  rw [pow_two,Matrix.mul_apply]
  exact sum_congr rfl fun z _ => by rw [u.symm z y]

theorem second_symm (x y : ι) : (G ^ 2) x y = (G ^ 2) y x := by
  rw [u.second,u.second]
  exact sum_congr rfl fun z _ => mul_comm _ _

theorem second_diag (x : ι) : (G ^ 2) x x = 4 := by
  rw [u.second,← u.four x]
  refine sum_congr rfl fun z _ => ?_
  rcases u.bin x z with e|e <;> simp [e]

theorem second_sum (x : ι) : (∑ y, (G ^ 2) x y) = 16 := by
  simp_rw [u.second]
  rw [sum_comm]
  have col (z : ι) : ∑ y, G y z = 4 := by
    simp_rw [u.symm _ z]
    exact u.four z
  simp_rw [← mul_sum,col]
  rw [← sum_mul,u.four]
  norm_num

theorem second_le {x y : ι} (ne : x ≠ y) :
    0 ≤ (G ^ 2) x y ∧ G x y + (G ^ 2) x y ≤ 1 := by
  let P := fun z => G x z = 1 ∧ G y z = 1
  have count : (G ^ 2) x y = ((univ.filter P).card : ℤ) := by
    rw [u.second, ← sum_boole]
    refine sum_congr rfl fun z _ => ?_
    rcases u.bin x z with i|i <;> rcases u.bin y z with j|j <;> simp [i,j]
  rw [count]
  refine ⟨by positivity,?_⟩
  rcases u.bin x y with e|e
  · have cap : (univ.filter P).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      obtain ⟨ix,iy⟩ := (mem_filter.mp hi).2
      obtain ⟨jx,jy⟩ := (mem_filter.mp hj).2
      exact by_contra fun ij => u.sq x y i j ne ij ix iy jx jy
    omega
  · have empty : univ.filter P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ix,iy⟩ := (mem_filter.mp hi).2
      exact zero_ne_one ((u.tri x y i e ix).symm.trans iy)
    rw [e,empty]; simp

def far (G : Matrix ι ι ℤ) (x y : ι) : ℤ :=
  1 + (if x = y then 3 else 0) - G x y - (G ^ 2) x y

theorem far_diag (x : ι) : far G x x = 0 := by
  simp [far,u.loop,u.second_diag]

theorem far_sum (x : ι) : (∑ y, far G x y) = (Fintype.card ι : ℤ) - 17 := by
  unfold far
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,u.four,u.second_sum]
  simp; ring

theorem far_nonneg (x y : ι) : 0 ≤ far G x y := by
  by_cases e : x = y
  · rw [e,u.far_diag]
  · simp only [far,ite_eq_right e]; have := u.second_le e; omega

theorem far_zero {x y : ι} (e : far G x y ≠ 0) :
    G x y = 0 ∧ (G ^ 2) x y = 0 := by
  have ne : x ≠ y := fun xy => e (xy ▸ u.far_diag _)
  simp only [far,ite_eq_right ne] at e
  have := u.second_le ne
  rcases u.bin x y with a|a <;> omega

end FourReg

end LeapsInBounds.Proofs.BookRamsey518
