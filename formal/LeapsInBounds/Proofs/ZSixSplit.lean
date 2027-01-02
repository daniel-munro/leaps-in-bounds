import LeapsInBounds.Proofs.ZSixDegree

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 356000
set_option maxRecDepth 45000

variable {M : Board 36} {i j k p a b c : I} {S T : Finset I}

def rise (M : Board 36) (i : I) := load M (bit (flipBoard M)) i

def part (M : Board 36) (i : I) (S : Finset I) := (adj M i) ∩ S

theorem rise_card (M : Board 36) (i : I) :
    rise M i = ((part M i (high (flipBoard M))).card:ℤ) := by
  unfold rise load bit part
  rw [sum_boole]
  congr 2

theorem rise_sum (h : Full M) : ∑ i, rise M i = 56 := by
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

theorem rise_cap (h : Full M) : ∑ i, (rise M i * rise M i - rise M i) ≤ 56 := by
  have k := pair_price h (bit (flipBoard M)) (bit_nonneg _) (bit_sum (reverse h)).le
  have a (j : I) :
      ((8:ℤ)-1)*bit (flipBoard M) j +
        ((deg (flipBoard M) j:ℤ)-1)*bit (flipBoard M) j*(bit (flipBoard M) j-1) =
        7*bit (flipBoard M) j := by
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

theorem high_zero (h : Full M) (a : i ∈ high M) : rise M i = 0 := by
  have t := codegree h i
  rw [contact h,high_deg.mp a] at t
  rw [rise_card] at t ⊢
  omega

theorem low_two (h : Full M) (a : i ∈ low M) : rise M i = 2 := by
  let f (j : I) : ℤ := 3 * rise M j - 4 + 4 * bit M j
  let g (j : I) := rise M j * rise M j - rise M j
  have e (j : I) (u : j ∈ low M) : g j - f j = (rise M j - 2)^2 := by
    unfold g f bit
    rw [ite_eq_right ((low_iff h).mp u)]
    ring
  have v (j : I) (_ : j ∈ univ) : f j ≤ g j := by
    rcases regular h j with t|t
    · exact sub_nonneg.mp ((e j t).symm ▸ sq_nonneg (rise M j-2))
    · unfold g f bit
      rw [high_zero h t,ite_eq_left t]
      decide
  by_contra n
  have p : 0 < g i - f i := by
    rw [e i a]
    exact sq_pos_of_ne_zero (by omega)
  have l := sum_lt_sum v ⟨i,mem_univ _,sub_pos.mp p⟩
  unfold f g at l
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,rise_sum h,bit_sum h,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at l
  exact (not_le.mpr l) (rise_cap h)

theorem high_part (h : Full M) (a : i ∈ high M) :
    (part M i (high (flipBoard M))).card = 0 := by
  have z := high_zero h a
  rw [rise_card] at z
  omega

theorem low_part (h : Full M) (a : i ∈ low M) :
    (part M i (high (flipBoard M))).card = 2 := by
  have z := low_two h a
  rw [rise_card] at z
  omega

theorem other_part (h : Full M) (i : I) :
    (part M i (low (flipBoard M))).card + (part M i (high (flipBoard M))).card = deg M i := by
  have z : part M i (low (flipBoard M)) = adj M i \ high (flipBoard M) := by
    ext; simp [part,low_iff (reverse h)]
  rw [z]
  exact card_sdiff_add_card_inter _ _

theorem high_low (h : Full M) (a : i ∈ high M) :
    (part M i (low (flipBoard M))).card = 7 := by
  have z := other_part h i
  rw [high_part h a,high_deg.mp a] at z
  omega

theorem low_low (h : Full M) (a : i ∈ low M) :
    (part M i (low (flipBoard M))).card = 4 := by
  have z := other_part h i
  rw [low_part h a,low_deg.mp a] at z
  omega

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
