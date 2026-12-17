import LeapsInBounds.Proofs.A21L45.Moments
namespace A21L45
open Finset
set_option maxHeartbeats 2000000

def B (x : Code) := 16*(N x 14+3*N x 16+6*N x 18+10*N x 20)-8004-A x

def ones (x : Code) (j : J) := ∑ i, bit (x i j)
def ev (x : Code) (j : J) : ℤ := 1-(ones x j)%2

theorem s_eq (x : Code) (j : J) : s x j = 46-2*ones x j := by
  simp [s,X,sg,ones,sum_sub_distrib,← mul_sum]

theorem sq4 (a : ℤ) (h : a % 4 = 2) : 4 ≤ a^2 := by
  rcases (show a ≤ -2 ∨ 2 ≤ a by omega) with hh|hh <;> nlinarith

theorem a_small (x : Code) (j : J) : 4*ev x j ≤ (s x j)^2 := by
  rw [s_eq]; unfold ev
  have := Int.emod_two_eq_zero_or_one (ones x j)
  rcases this with h|h
  · rw [h]; exact sq4 _ (by omega)
  · rw [h]; simpa using sq_nonneg (46-2*ones x j)

theorem small_pair (x : Code) (k l : J) :
    4*(1-ev x k-ev x l+2*ev x k*ev x l) + (if k=l then 2112 else 0) ≤ (t x k l)^2 := by
  by_cases he : k=l
  · subst l
    have q (a : Bool) : sg a * sg a = 1 := by cases a <;> decide
    have et : t x k k = 46 := by simp [t,X,q]
    rw [et]; unfold ev; rcases Int.emod_two_eq_zero_or_one (ones x k) with h|h <;> norm_num [h]
  have q (a b : Bool) : sg a * sg b = 1-2*bit a-2*bit b+4*(bit a * bit b) := by
    cases a <;> cases b <;> decide
  have eq : t x k l = 46 - 2*ones x k - 2*ones x l + 4*(∑ i, bit (x i k) * bit (x i l)) := by
    simp [t,X,ones,q,sum_add_distrib,sum_sub_distrib,← mul_sum]
  have z := sq_nonneg (t x k l)
  unfold ev; rcases Int.emod_two_eq_zero_or_one (ones x k) with a|a <;>
    rcases Int.emod_two_eq_zero_or_one (ones x l) with b|b <;> norm_num [he,a,b] <;>
    first | exact z | exact sq4 _ (by omega)

theorem columns {x : Code} (g : Good x) : 400 ≤ B x ∧ 584 ≤ B x + 5*A x := by
  let k := ∑ j, ev x j
  have u : 4*k ≤ A x := by unfold k A; rw [mul_sum]; exact sum_le_sum (fun i _ => a_small x i)
  have z : 4*(441-21*k-21*k+2*k*k)+21*2112 ≤ energy x := by
    have eq := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => small_pair x i j))
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,sum_ite_eq,mem_univ,ite_true] at eq
    rw [← sum_mul, ← mul_sum] at eq
    unfold energy k
    convert eq using 1
    ring
  have b : energy x = 21*46^2 + 2*B x := by unfold B; have := momentB g; omega
  have hmin : 0 ≤ (k-10)*(k-11) := by
    rcases (show k≤10 ∨ 11≤k by omega) with t|t <;> nlinarith
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (k-8)]

/-- A fixed ten rows suffice: expand the nonnegative sum of squares of
    their column sums minus three times the full column sums. -/
theorem ten_energy {x : Code} (g : Good x) (S : Finset R) (hs : S.card = 10) :
    6*(∑ i ∈ S, H x i) ≤ 300 + 9*A x := by
  let u := fun j => ∑ i ∈ S, X x i j
  have eq : (∑ j, u j ^ 2) = ∑ i ∈ S, ∑ k ∈ S, dot x i k := by
    simp only [sq,u,sum_mul_sum,dot]; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
  have norm : (∑ j, u j ^ 2) ≤ 300 := by
    rw [eq]
    have h (i : R) (hi : i ∈ S) : ∑ k ∈ S, dot x i k ≤ 30 := by
      calc
        _ ≤ ∑ k ∈ S, (1 + if i=k then (20:ℤ) else 0) := by
          apply sum_le_sum; intro k _; rw [dot_dist]; split
          · subst k; rw [Dself]; omega
          · rename_i ne; have := (g i k ne).1; omega
        _ = 30 := by simp [sum_add_distrib,hi,hs]
    exact (sum_le_sum h).trans (by simp [hs])
  have cross : (∑ i ∈ S, H x i) = ∑ j, u j * s x j := by unfold H u; rw [sum_comm]; simp only [sum_mul]
  have z : 0 ≤ ∑ j, (u j ^ 2 - 6*(u j * s x j) + 9*(s x j)^2) := by
    apply sum_nonneg; intro j _; nlinarith [sq_nonneg (u j-3*s x j)]
  rw [cross]; unfold A
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at z
  omega
end A21L45