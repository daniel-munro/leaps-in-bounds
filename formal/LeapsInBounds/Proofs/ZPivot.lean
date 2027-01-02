import LeapsInBounds.Proofs.ZBlankLimit

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}

theorem a_total (M : Large) : ∑ i, a (deg M i) = (ones M : ℤ) - 234 := by
  simp [a,sum_sub_distrib,degrees]

theorem local_bonus (M : Large) (x : I) : bonus (deg M x) ≤ reserve M := by
  exact single_le_sum (s:=univ) (f:=fun j => bonus (deg M j))
    (fun _ _ => bonus_nonneg _) (mem_univ x)

theorem join_eq (M : Large) (e : ones M = 236) (c : small M = 8) (b : reserve M = 0)
    (j : I) : a (deg M j) + 2 * low (deg M j) = 1 := by
  have h (x : I) (_ : x ∈ (univ : F)) : a (deg M x) + 2 * low (deg M x) ≤ 1 := by
    have t := (local_bonus M x).trans_eq b
    have := deg_max M x
    generalize deg M x = n at *
    interval_cases n <;> norm_num [a,low,bonus] at *
  apply (sum_eq_sum_iff_of_le h).mp _ j (mem_univ j)
  rw [sum_add_distrib,a_total,e,← mul_sum,← small,c,sum_const,nsmul_eq_mul]
  norm_num

theorem extremes (cl : clear M 5 univ univ) (big : ones M = 236)
    (c : small (flipBoard M) = 8) (b : reserve (flipBoard M) = 0) : False := by
  have h (x : I) (_ : x ∈ (univ : F)) : S M x ≤ 2 := by
    have t := sum_limit cl big.ge x
    by_cases e : deg M x = 12
    · have s := sum_congr (s₁:=adj M x) rfl
        (fun j _ => join_eq (flipBoard M) (by rwa [count_flip]) c b j)
      rw [sum_add_distrib,←mul_sum,← S,← X,sum_const,nsmul_eq_mul,
          ← show deg M x = (adj M x).card from rfl,e] at s
      simp [low,e] at t
      omega
    · simpa [low,e] using t
  have z := sum_le_sum h
  rw [accounting,big,c,b,sum_const,nsmul_eq_mul] at z
  norm_num at z

theorem pivot (cl : clear M 5 univ univ) (big : ones M = 236)
    (leaner : small M ≤ small (flipBoard M)) : ∃ i, deg M i = 13 ∧ S M i = 2 := by
  by_contra! no
  have h (x : I) (_ : x ∈ (univ : F)) :
      S M x ≤ 1 + 3 * low (deg M x) + a (deg M x) := by
    have t := sum_limit cl big.ge x
    have := next_min cl big.ge x
    have := no x
    unfold low a at *
    split_ifs at * <;> omega
  have z := sum_le_sum h
  rw [accounting,big,sum_add_distrib,sum_add_distrib,←mul_sum,←small,a_total,big,
    sum_const,nsmul_eq_mul] at z
  change _ ≤ (18:ℤ)*1+3*small M+_ at z
  have := reserve_nonneg (flipBoard M)
  have := lean_side cl big.ge
  exact extremes cl big (by omega) (by omega)

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
