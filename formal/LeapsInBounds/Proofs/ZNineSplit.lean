import LeapsInBounds.Proofs.ZNineDegree

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 3900000
set_option maxRecDepth 45000

variable {M : Board 39} {i j k p a b c : I} {S T : Finset I}

def rise (M : Board 39) (i : I) := load M (bit (flipBoard M)) i

def part (M : Board 39) (i : I) (S : Finset I) := (adj M i) ∩ S

theorem rise_card (M : Board 39) (i : I) :
    rise M i = ((part M i (high (flipBoard M))).card:ℤ) := by
  unfold rise load bit part
  rw [sum_boole]
  congr 2

theorem rise_sum (h : Full M) : ∑ i, rise M i = 140 := by
  unfold rise
  rw [load_sum]
  have a (j : I) : (deg (flipBoard M) j:ℤ)*bit (flipBoard M) j =
      7*bit (flipBoard M) j := by
    unfold bit
    by_cases t : j ∈ high (flipBoard M)
    · rw [ite_eq_left t,high_deg.mp t]
      rfl
    · rw [ite_eq_right t,mul_zero,mul_zero]
  simp_rw [a]
  rw [← mul_sum,bit_sum (reverse h)]
  decide

theorem rise_cap (h : Full M) : ∑ i, (rise M i * rise M i - rise M i) ≤ 380 := by
  have k := pair_price h (bit (flipBoard M)) (bit_nonneg _) (bit_sum (reverse h)).le
  have a (j : I) :
      ((20:ℤ)-1)*bit (flipBoard M) j +
        ((deg (flipBoard M) j:ℤ)-1)*bit (flipBoard M) j*(bit (flipBoard M) j-1) =
        19*bit (flipBoard M) j := by
    unfold bit
    split <;> ring
  simp_rw [a] at k
  rw [←mul_sum,bit_sum (reverse h)] at k
  exact k

theorem contact (h : Full M) (i : I) :
    ∑ j ∈ adj M i, ((deg (flipBoard M) j:ℤ)-1) = 5*deg M i + rise M i := by
  have q (j : I) : (deg (flipBoard M) j:ℤ)-1 = 5 + bit (flipBoard M) j := by
    rw [bit_deg (reverse h)]
    ring
  simp_rw [q]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem rise_hi (h : Full M) (a : i ∈ high M) : rise M i ≤ 3 := by
  have t := codegree h i
  rw [contact h,high_deg.mp a] at t
  omega

theorem sharp (h : Full M) (i : I) :
    (rise M i * rise M i - rise M i) = 8 * rise M i - 20 + 2 * bit M i := by
  let f (j : I) : ℤ := 8 * rise M j - 20 + 2 * bit M j
  let g (j : I) := rise M j * rise M j - rise M j
  have v (j : I) (_ : j ∈ univ) : f j ≤ g j := by
    by_cases u : j ∈ high M
    · unfold g f bit
      rw [ite_eq_left u]
      have := rise_hi h u
      nlinarith [sq_nonneg (rise M j-3)]
    unfold g f bit
    rw [ite_eq_right u]
    linarith [linear_lower (rise M j) 4]
  refine le_antisymm ?_ (v i (mem_univ _))
  by_contra! n
  have l := sum_lt_sum v ⟨i,mem_univ _,n⟩
  unfold f g at l
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,rise_sum h,bit_sum h,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at l
  exact (not_le.mpr l) (rise_cap h)

theorem high_three (h : Full M) (a : i ∈ high M) : rise M i = 3 := by
  have s := sharp h i
  unfold bit at s
  rw [ite_eq_left a] at s
  have u := rise_hi h a
  nlinarith [sq_nonneg (rise M i-3)]

theorem low_split (h : Full M) (a : i ∈ low M) : rise M i = 4 ∨ rise M i = 5 := by
  have s := sharp h i
  unfold bit at s
  rw [ite_eq_right ((low_iff h).mp a)] at s
  have t : (rise M i-4)*(rise M i-5)=0 := by linarith
  rcases mul_eq_zero.mp t with z|z <;> omega

theorem high_part (h : Full M) (a : i ∈ high M) :
    (part M i (high (flipBoard M))).card = 3 := by
  have z := high_three h a
  rw [rise_card] at z
  omega

theorem other_part (h : Full M) (i : I) :
    (part M i (low (flipBoard M))).card + (part M i (high (flipBoard M))).card = deg M i := by
  have z : part M i (low (flipBoard M)) = adj M i \ high (flipBoard M) := by
    ext; simp [part,low_iff (reverse h)]
  rw [z]
  exact card_sdiff_add_card_inter _ _

theorem high_low (h : Full M) (a : i ∈ high M) :
    (part M i (low (flipBoard M))).card = 4 := by
  have z := other_part h i
  rw [high_part h a,high_deg.mp a] at z
  omega


end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
