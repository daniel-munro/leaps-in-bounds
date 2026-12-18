import LeapsInBounds.Proofs.A25.Normalize

namespace A25
open Finset
set_option maxHeartbeats 3000000

/-- The row sum is M+24−4 times the ordered distance excess. -/
theorem rowH {m : ℕ} {x : Code m} (g : Good x) (i : Fin m) :
    H x i = (m:ℤ) + 24 - 4*(deg x 14 i + 2*deg x 16 i + 3*deg x 18 i +
      4*deg x 20 i + 5*deg x 22 i + 6*deg x 24 i) := by
  have id (j : Fin m) : dot x i j = 1 + (if i=j then (24:ℤ) else 0) -
      4*(E x 14 i j+2*E x 16 i j+3*E x 18 i j+4*E x 20 i j+
        5*E x 22 i j+6*E x 24 i j) := by
    rw [dot_dist]; by_cases h : i=j
    · subst j; simp [Dself,E]
    rcases lengths g i j h with v|v|v|v|v|v|v <;> simp [E,h,v]
  have u : H x i = ∑ j, dot x i j := by
    unfold H s dot; simp only [mul_sum]; rw [sum_comm]
  rw [u]; simp only [id, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp [deg]

theorem momentA {m : ℕ} {x : Code m} (g : Good x) :
    A x = (m:ℤ)*((m:ℤ)+24) - 4*(N x 14 + 2*N x 16 + 3*N x 18 +
      4*N x 20 + 5*N x 22 + 6*N x 24) := by
  have h : A x = ∑ i, H x i := by
    unfold A H; rw [sum_comm (s := (univ : Finset (Fin m)))]; simp only [sq,← sum_mul,s]
  rw [h]; simp only [rowH g,sum_sub_distrib,sum_add_distrib,← mul_sum]
  simp [N]
  ring

theorem energy_rows {m : ℕ} (x : Code m) :
    energy x = ∑ i, ∑ j, (dot x i j)^2 := by
  have re {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → ℤ) :
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    simp_rw [show ∀ i, (∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ j, f i j k l from
      fun i => by rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_comm]]
    rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_comm]
  simp only [energy,t,dot,sq,sum_mul_sum]
  rw [re]
  repeat' first | apply sum_congr rfl; intro _ _
  ring

/-- Second distance moment. The coefficients are r(r−1), r=(D−12)/2. -/
theorem momentB {m : ℕ} {x : Code m} (g : Good x) :
    energy x + 2*A x = 3*(m:ℤ)^2 + 672*(m:ℤ) +
      16*(2*N x 16 + 6*N x 18 + 12*N x 20 + 20*N x 22 + 30*N x 24) := by
  have id (i j : Fin m) : (dot x i j)^2 + 2*dot x i j =
      3 + (if i=j then (672:ℤ) else 0) +
      16*(2*E x 16 i j+6*E x 18 i j+12*E x 20 i j+20*E x 22 i j+30*E x 24 i j) := by
    rw [dot_dist]; by_cases h : i=j
    · subst j; simp [Dself,E]
    rcases lengths g i j h with v|v|v|v|v|v|v <;> norm_num [E,h,v]
  have ha : A x = ∑ i, ∑ j, dot x i j := by
    unfold A dot; simp only [sq,sum_mul_sum,s]; rw [sum_comm]; apply sum_congr rfl
    intro i _; rw [sum_comm]
  rw [ha,energy_rows]; simp only [mul_sum, ← sum_add_distrib]
  simp only [id, sum_add_distrib, ← mul_sum]
  simp [N,deg]; ring

/-- B is defined so that energy = 25 M^2 + 2 B. -/
def B {m : ℕ} (x : Code m) : ℤ :=
  8*(2*N x 16 + 6*N x 18 + 12*N x 20 + 20*N x 22 + 30*N x 24) +
  4*(N x 14 + 2*N x 16 + 3*N x 18 + 4*N x 20 + 5*N x 22 + 6*N x 24) -
  12*(m:ℤ)*((m:ℤ)-26)

theorem energy_eq {m : ℕ} {x : Code m} (g : Good x) :
    energy x = 25*(m:ℤ)^2 + 2*B x := by
  have a := momentA g
  have b := momentB g
  unfold B
  nlinarith [a, b]

theorem sumAB {m : ℕ} {x : Code m} (g : Good x) :
    A x + B x = 8*(2*N x 16 + 6*N x 18 + 12*N x 20 + 20*N x 22 + 30*N x 24) -
      (m:ℤ)*(11*(m:ℤ)-336) := by
  have a := momentA g
  unfold B
  nlinarith [a]

theorem sumAB54 {x : Code 54} (g : Good x) :
    A x + B x = 16*N x 16 + 48*N x 18 + 96*N x 20 + 160*N x 22 + 240*N x 24 - 13932 := by
  have h := sumAB g
  norm_num at h ⊢
  omega

theorem sumAB55 {x : Code 55} (g : Good x) :
    A x + B x = 16*N x 16 + 48*N x 18 + 96*N x 20 + 160*N x 22 + 240*N x 24 - 14795 := by
  have h := sumAB g
  norm_num at h ⊢
  omega

end A25
