module

public import LeapsInBounds.Proofs.BookRamsey720.Matrices

@[expose] public section

/-!
# Row bounds when only one vertex has degree 22
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Matrix Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j : V}

noncomputable section

variable (h : Avoiding 6 19 A) (m : mass A 23 = 1)
include h m

theorem one_low (li : deg A i = 22) : near A 23 i = 0 ∧ row A i = 0 := by
  have := low_row li
  have := near_lt h li
  have := near_nonneg h i
  omega

theorem high_cnt (hi : deg A i = 23) :
    (near A 23 i = 0 ∧ row A i = 3) ∨ (near A 23 i = 1 ∧ row A i = 5) := by
  have := near_nonneg h i
  have z := near_le h (cap h) i
  rw [loss,hi] at z
  have := high_row hi
  omega

theorem one_tight (li : deg A i = 22) (j : V) : slack A i j = 0 := by
  have := one_low h m li
  have := dw h i j
  have := dn h i j
  simp only [slack, show D A i j = 0 by omega, Int.cast_zero]

omit m in
theorem weight_pos (i : V) : 0 < weight A i := by
  rcases levels h i with li|hi
  · norm_num [weight, a_low li]
  norm_num [weight, a_high hi]

theorem abs_z (i j : V) :
    |Z A i j| = slack A i j + (a A i+a A j)/11 + (if i=j then 40/11*a A i else 0) := by
  by_cases e : i=j
  · subst j
    rcases levels h i with li|hi
    · norm_num [rz, a_low li, slack, dd h]
    norm_num [rz, a_high hi, slack, dd h]
  rw [rz,ite_eq_right e,ite_eq_right e]
  rcases levels h i with li|hi
  · rw [one_tight h m li, a_low li]
    rcases levels h j with lj|hj
    · norm_num [a_low lj]
    norm_num [a_high hj]
  rcases levels h j with lj|hj
  · have z : slack A i j = slack A j i := by rw [slack,slack,dsymm h]
    rw [z, one_tight h m lj, a_low lj, a_high hi]
    norm_num
  have n : 0 ≤ slack A i j := by unfold slack;exact_mod_cast dn h i j
  simp [a_high hi,a_high hj,abs_of_nonneg n]

theorem row_norm (i : V) :
    normRow (Z A) i = (row A i:ℝ) + (95*a A i+1)/11 := by
  unfold normRow
  simp only [abs_z h m, sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, a_sum m, ssum, sum_ite_eq, mem_univ, ite_true]
  norm_num
  ring

theorem weighted_row (i : V) : ∑ j, |Z A i j| * weight A j ≤ 11/2 * weight A i := by
  have p (j : V) : |Z A i j| * weight A j =
      slack A i j + (a A i + (3+2*a A i)*a A j)/11 +
        (if i=j then 120/11*a A i else 0) := by
    rw [abs_z h m, weight]
    by_cases e : i = j
    · subst j
      rcases levels h i with li|hi
      · rw [a_low li,one_tight h m li];norm_num
      rw [a_high hi];norm_num
    rw [ite_eq_right e,ite_eq_right e]
    rcases levels h j with lj|hj
    · have z : slack A i j = slack A j i := by rw [slack,slack,dsymm h]
      rw [z,one_tight h m lj, a_low lj];ring
    rw [a_high hj];ring
  rw [sum_congr rfl (fun j _ => p j)]
  simp only [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, a_sum m, ssum, sum_ite_eq, mem_univ, ite_true, weight]
  rcases levels h i with li|hi
  · norm_num [(one_low h m li).2,a_low li]
  rcases high_cnt h m hi with g|g <;> norm_num [g.2,a_high hi]

theorem norm_size : ∑ i, (normRow (Z A) i)^2 ≤ 960 := by
  have p (i : V) : (normRow (Z A) i)^2 =
      (34/11)^2 + ((56/11)^2 - (34/11)^2)*(near A 23 i:ℝ) +
        ((96/11)^2 - (34/11)^2)*a A i := by
    rw [row_norm h m]
    rcases levels h i with li|hi
    · obtain ⟨a,b⟩ := one_low h m li
      norm_num [a,b,a_low li]
    rcases high_cnt h m hi with ⟨a,b⟩|⟨a,b⟩ <;> norm_num [a,b,a_high hi]
  rw [sum_congr rfl (fun i _ => p i)]
  have tt : ∑ i, (near A 23 i:ℝ) = 22 := by
    rw [← Int.cast_sum, total_near h, m]
    norm_num
  simp only [sum_add_distrib, ← mul_sum, a_sum m, tt, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

theorem sums : (∑ i, row A i) = 206 ∧ (0 ≤ ∑ i, spent A i) ∧ (∑ i, spent A i) ≤ 152 := by
  have r (i) : row A i = 3 + 2*near A 23 i - 3*loss A 23 i := by
    rcases levels h i with li|hi
    · obtain ⟨a,b⟩ := one_low h m li
      norm_num [a,b,loss,li]
    rw [high_row hi,m,loss,hi]
    ring
  have e : ∑ i, row A i = 206 := by
    rw [sum_congr rfl (fun i _ => r i),sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,total_near h,← mass,m]
    norm_num
  have pt (i) : spent A i ≤ row A i - 1 + loss A 23 i := by
    obtain ⟨j,ej⟩ := spent_even h i
    have := sr h i
    unfold loss
    rcases levels h i with li|hi
    · omega
    have := high_cnt h m hi
    omega
  have z := sum_le_sum (s:=univ) fun i _ => pt i
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mass,e,m] at z
  exact ⟨e,sum_nonneg (fun i _ => sn h i),by omega⟩

end

end LeapsInBounds.Proofs.BookRamsey720
