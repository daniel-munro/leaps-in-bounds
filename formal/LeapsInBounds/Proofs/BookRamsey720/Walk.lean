module

public import LeapsInBounds.Proofs.BookRamsey720.Degree

@[expose] public section

/-!
# Two ways to count walks of length three
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j : V}

def walk (A : Graph) (i j : V) := ∑ x, A j x * D A i x

theorem dform (A : Graph) (i x : V) :
    D A i x = 12 - loss A 23 i - loss A 23 x +
      A i x * (-6 + loss A 23 i + loss A 23 x) - common A i x +
      (if i = x then 11 + loss A 23 i else 0) := by
  unfold D deficit loss
  norm_num
  split_ifs <;> ring

variable (h : Avoiding 6 19 A)
include h

theorem walk_nn (i j : V) : 0 ≤ walk A i j :=
  sum_nonneg fun x _ => mul_nonneg (nonneg h j x) (dn h i x)

theorem walk_le (i j : V) : walk A i j + D A i j ≤ row A i := by
  have p (x : V) : A j x * D A i x + (if j = x then D A i j else 0) ≤ D A i x := by
    by_cases e : j = x
    · subst x; simp [h.loopless]
    rw [ite_eq_right e, add_zero]
    exact mul_le_of_le_one_left (dn h i x) (bit h j x)
  have z := sum_le_sum (s:=univ) fun x _ => p x
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _)] at z
  exact z

theorem dw (i j : V) : D A i j ≤ row A i := by
  linarith only [walk_le h i j,walk_nn h i j]

theorem walk_single {x : V} (jx : A j x = 1) (i : V) : D A i x ≤ walk A i j := by
  have a := single_le_sum (s:=univ) (f:=fun y => A j y * D A i y)
    (fun y _ => mul_nonneg (nonneg h j y) (dn h i y)) (mem_univ x)
  rw [jx, one_mul] at a
  exact a

theorem walk_union {x : V} (xj : x ≠ j) (jx : A j x = 0) (i : V) :
    walk A i j + D A i j + D A i x ≤ row A i := by
  have p (y : V) : A j y * D A i y + (if j = y then D A i j else 0) +
      (if x = y then D A i x else 0) ≤ D A i y := by
    by_cases e : j = y
    · subst y; simp [h.loopless, xj]
    by_cases f : x = y
    · subst y; simp [jx, xj.symm]
    rw [ite_eq_right e, ite_eq_right f, add_zero, add_zero]
    exact mul_le_of_le_one_left (dn h i y) (bit h j y)
  have z := sum_le_sum (s:=univ) fun y _ => p y
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at z
  exact z

private theorem expand_walk (i j : V) :
    walk A i j = (12-loss A 23 i)*deg A j - near A 23 j +
      (-6+loss A 23 i)*common A i j +
      (∑ x, A i x * A j x * loss A 23 x) -
      (∑ x, A j x * common A i x) + A j i * (11+loss A 23 i) := by
  have p (x : V) :
      A j x * D A i x = (12-loss A 23 i)*A j x - A j x*loss A 23 x +
        (-6+loss A 23 i)*(A i x * A x j) + A i x*A j x*loss A 23 x -
        A j x*common A i x + (if i = x then A j i*(11+loss A 23 i) else 0) := by
    rw [dform, h.symm x j]
    split_ifs with e
    · subst x; ring
    ring
  rw [walk, sum_congr rfl (fun x _ => p x)]
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  rfl

private theorem flip_three (i j : V) :
    ∑ x, A j x * common A i x = ∑ x, A i x * common A j x := by
  simp only [common, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [h.symm y x]; ring

theorem walk_eq (i j : V) :
    walk A j i - walk A i j = near A 23 j - near A 23 i +
      (loss A 23 j - loss A 23 i) * (-11 + A i j + common A i j) := by
  have sp : (∑ x, A i x * A j x * loss A 23 x) = ∑ x, A j x * A i x * loss A 23 x :=
    sum_congr rfl fun x _ => by ring
  rw [expand_walk h j i, expand_walk h i j, sp, flip_three h i j, comm h j i, h.symm j i]
  unfold loss
  ring

theorem walk_mixed (hi : deg A i = 23) (lj : deg A j = 22) :
    walk A j i - walk A i j = near A 23 j - near A 23 i - 4*A i j - D A i j := by
  have ne : i ≠ j := by intro e; rw [e] at hi; omega
  rw [walk_eq h]
  rcases h.binary i j with e|e
  · rw [blue ne e]
    simp [loss, hi, lj, e]
    ring
  rw [red h e]
  simp [loss, hi, lj, e]
  ring

end LeapsInBounds.Proofs.BookRamsey720
