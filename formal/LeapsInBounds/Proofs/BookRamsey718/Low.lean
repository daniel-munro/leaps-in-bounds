module

public import LeapsInBounds.Proofs.BookRamsey718.HighPages

@[expose] public section

/-!
# Forcing the number of low neighbours of a high vertex
-/

namespace LeapsInBounds.Proofs.BookRamsey718

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o v : V}

def low (A : Graph) (x : V) : ℤ := if deg A x = 22 then 0 else 1
def count (A : Graph) := ∑ x, low A x
def around (A : Graph) (o : V) := ∑ x, A o x * low A x

theorem low_nn (A : Graph) (x : V) : 0 ≤ low A x := by unfold low; split <;> decide

theorem low_le (mx : ∀ i, deg A i ≤ 22) (x : V) : low A x ≤ loss A 22 x := by
  have := mx x
  unfold low loss
  split <;> omega

theorem low_sum (A : Graph) (s : Finset V) :
    (∑ x ∈ s, low A x) = (s.card:ℤ) - ((high A s).card:ℤ) := by
  have eq : ∀ x, low A x = 1 - (if deg A x = 22 then (1:ℤ) else 0) := by
    intro x
    unfold low
    split <;> decide
  rw [sum_congr rfl (fun x _ => eq x),sum_sub_distrib,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
  rfl

theorem around_sum (h : Avoiding 6 17 A) (o : V) :
    ∑ x ∈ redNeighbors A o, low A x = around A o := nei_sum h _ _

theorem around_le (h : Avoiding 6 17 A) (mx : ∀ i, deg A i ≤ 22) (o : V) :
    around A o ≤ near A 22 o := by
  rw [← around_sum h,← near_nei h]
  exact sum_le_sum fun x _ => low_le mx x

theorem page_sum (h : Avoiding 6 17 A) (o v : V) :
    (∑ x ∈ redNeighbors A o, A v x * low A x) = ∑ x ∈ pages A o v, low A x := by
  rw [nei_sum h,pages,← univ_inter (redCommon A o v),← filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rcases h.binary o x with a|a <;> rcases h.binary v x with b|b <;> simp [a,b]

theorem min_low (h : Avoiding 6 17 A) (mx : ∀ i, deg A i ≤ 22) (ho : deg A o = 22) :
    22 ≤ 3*around A o + spent A o := by
  let U := redNeighbors A o
  have cap := (price22 h mx ho).2.2
  have lower (x : V) (hx : x ∈ U) : 3*(1-low A x-D A o x) ≤ ∑ y ∈ U, A x y * low A y := by
    have e := mem_redNeighbors.mp hx
    have d := dn h o x
    have z : 0 ≤ ∑ y ∈ U, A x y * low A y :=
      sum_nonneg fun y _ => mul_nonneg (nonneg h x y) (low_nn A y)
    by_cases a : deg A x = 22
    · by_cases b : D A o x = 0
      · have p : common A o x = 6 := by rw [red h e,b]; decide
        have t := high_pages h cap e ho a p
        have q : ((pages A o x).card:ℤ) = 6 := (card_redCommon h o x).trans p
        rw [page_sum h,low_sum,q,b,low,ite_eq_left a]
        omega
      have := low_nn A x
      omega
    rw [low,ite_eq_right a]
    omega
  have upper (x : V) (hx : x ∈ U) : contacts A U x * low A x ≤ 6 * low A x := by
    refine mul_le_mul_of_nonneg_right ?_ (low_nn A x)
    rw [contacts_nei h]
    exact h.red_cap o x (mem_redNeighbors.mp hx)
  have r := (sum_le_sum lower).trans ((contacts_trans U h (low A)).le.trans (sum_le_sum upper))
  unfold U at r
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,spent_nei h,around_sum h,
    sum_const,nsmul_eq_mul,card_redNeighbors h,ho] at r
  omega

theorem high_row (h : Avoiding 6 17 A) (mx : ∀ i, deg A i ≤ 22) (ho : deg A o = 22) :
    around A o = 8 ∧ near A 22 o = 8 ∧ row A o = 22 - mass A 22 := by
  have z := row_eq A 22 o
  norm_num [beta,loss,ho] at z
  have b := (price22 h mx ho).1
  have p := min_low h mx ho
  obtain ⟨n,w⟩ := spent_even h o
  have := sn h o
  have := around_le h mx o
  omega
end LeapsInBounds.Proofs.BookRamsey718
