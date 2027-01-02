import LeapsInBounds.Proofs.ZFortyDegree

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

variable {M : Board 40} {i j k p a b c : I} {S T : Finset I}

def rise (M : Board 40) (i : I) := load M (bit (flipBoard M)) i

def part (M : Board 40) (i : I) (S : Finset I) := (adj M i) ∩ S

theorem rise_card (M : Board 40) (i : I) :
    rise M i = ((part M i (high (flipBoard M))).card:ℤ) := by
  unfold rise load bit part
  rw [sum_boole]
  congr 2

theorem rise_sum (h : Full M) : ∑ i, rise M i = 175 := by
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

theorem rise_cap (h : Full M) : ∑ i, (rise M i * rise M i - rise M i) ≤ 600 := by
  have k := pair_price h (bit (flipBoard M)) (bit_nonneg _) (bit_sum (reverse h)).le
  have a (j : I) :
      ((25:ℤ)-1)*bit (flipBoard M) j +
        ((deg (flipBoard M) j:ℤ)-1)*bit (flipBoard M) j*(bit (flipBoard M) j-1) =
        24*bit (flipBoard M) j := by
    unfold bit
    split <;> ring
  simp_rw [a] at k
  rw [←mul_sum,bit_sum (reverse h)] at k
  exact k

theorem rise_le (h : Full M) (i : I) : rise M i ≤ 5 := by
  by_contra! bad
  have z (j : I) (_ : j ∈ univ) : 8*rise M j - 20 ≤ rise M j * rise M j - rise M j :=
    linear_lower (rise M j) 4
  have t : 8*rise M i - 20 < rise M i * rise M i - rise M i := by
    nlinarith [show (0:ℤ) < (rise M i-4)*(rise M i-5) from mul_pos (by omega) (by omega)]
  have g := sum_lt_sum z ⟨i,mem_univ _,t⟩
  rw [sum_sub_distrib,←mul_sum,rise_sum h,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at g
  exact (not_le.mpr g) (rise_cap h)

theorem contact (h : Full M) (i : I) :
    ∑ j ∈ adj M i, ((deg (flipBoard M) j:ℤ)-1) = 5*deg M i + rise M i := by
  have q (j : I) : (deg (flipBoard M) j:ℤ)-1 = 5 + bit (flipBoard M) j := by
    rw [bit_deg (reverse h)]
    ring
  simp_rw [q]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem rise_line (h : Full M) (i : I) : (deg M i:ℤ) + rise M i = 11 := by
  have l (j : I) (_ : j ∈ (univ : Finset I)) : (deg M j:ℤ) + rise M j ≤ 11 := by
    have k := codegree h j
    rw [contact h] at k
    have t := rise_le h j
    rcases regular h j with g|g
    · rw [low_deg.mp g] at k ⊢
      omega
    · rw [high_deg.mp g] at k ⊢
      omega
  apply eq_of_le_of_not_lt (l i (mem_univ _))
  intro s
  have p := sum_lt_sum l ⟨i,mem_univ _,s⟩
  rw [sum_add_distrib,degrees,rise_sum h,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at p
  have := h.large
  omega

theorem high_part (h : Full M) (a : i ∈ high M) :
    (part M i (high (flipBoard M))).card = 4 := by
  have z := rise_line h i
  rw [high_deg.mp a,rise_card] at z
  omega

theorem low_part (h : Full M) (a : i ∈ low M) :
    (part M i (high (flipBoard M))).card = 5 := by
  have z := rise_line h i
  rw [low_deg.mp a,rise_card] at z
  omega

theorem other_part (h : Full M) (i : I) :
    (part M i (low (flipBoard M))).card + (part M i (high (flipBoard M))).card = deg M i := by
  have z : part M i (low (flipBoard M)) = adj M i \ high (flipBoard M) := by
    ext; simp [part,low_iff (reverse h)]
  rw [z]
  exact card_sdiff_add_card_inter _ _

theorem high_low (h : Full M) (a : i ∈ high M) :
    (part M i (low (flipBoard M))).card = 3 := by
  have z := other_part h i
  rw [high_part h a,high_deg.mp a] at z
  omega

theorem low_low (h : Full M) (a : i ∈ low M) :
    (part M i (low (flipBoard M))).card = 1 := by
  have z := other_part h i
  rw [low_part h a,low_deg.mp a] at z
  omega

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
