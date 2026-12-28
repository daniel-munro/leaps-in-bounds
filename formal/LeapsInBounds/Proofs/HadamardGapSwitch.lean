module
public import LeapsInBounds.Proofs.HadamardGapEnergy

/-!
Switch signs according to the row and column sums modulo four.
This preserves all squared inner products. The last lemma records
the divisibility coming from unordered pairs of indices.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardGap
open LeapsInBounds.HadamardMaxdet Matrix Finset
set_option maxHeartbeats 700000

variable {n : ℕ} {M : Mat n}

def phase (M : Mat n) (i : Fin n) : ℤ := if total M i % 4 = 1 then 1 else -1
def switched (M : Mat n) : Mat n :=
  Matrix.of fun i j => phase M i * M i j * phase Mᵀ j

theorem phase_sign (A : Mat n) (i : Fin n) : phase A i = 1 ∨ phase A i = -1 := by
  unfold phase
  split <;> simp

theorem switch_sign (hm : IsSignMatrix M) : IsSignMatrix (switched M) := by
  intro i j
  simp only [switched,Matrix.of_apply]
  rcases phase_sign M i with a|a <;> rcases phase_sign Mᵀ j with b|b <;>
    rcases hm i j with c|c <;> simp [a,b,c]

theorem switch_T (M : Mat n) : (switched M)ᵀ = switched Mᵀ := by
  ext i j
  simp [switched]
  ring

theorem switch_corr (M : Mat n) (i j : Fin n) :
    corr (switched M) i j = phase M i * phase M j * corr M i j := by
  simp only [corr,switched,Matrix.of_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rcases phase_sign Mᵀ k with a|a <;> rw [a] <;> ring

theorem congruence (hm : IsSignMatrix M) (i j : Fin n) :
    (corr M i j - total M i - total M j + (n:ℤ)) % 4 = 0 := by
  have h : 4 ∣ ∑ k, (M i k * M j k - M i k - M j k + 1) := by
    apply Finset.dvd_sum
    intro k _
    rcases hm i k with a|a <;> rcases hm j k with b|b <;> rw [a,b] <;> decide
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact Int.emod_eq_zero_of_dvd h

theorem switch_row (hn : n % 4 = 1) (hm : IsSignMatrix M) (i j : Fin n) :
    4 ∣ err (switched M) i j := by
  have odd (k : Fin n) : total M k % 2 = 1 := by
    have h := congruence hm k k
    rw [diagonal hm] at h
    omega
  have hi := odd i
  have hj := odd j
  have h := congruence hm i j
  apply Int.dvd_of_emod_eq_zero
  unfold err
  rw [switch_corr]
  unfold phase
  split_ifs <;> simp only [neg_mul, mul_neg, one_mul,neg_neg] <;> omega

theorem switch_normal (hn : n % 4 = 1) (hm : IsSignMatrix M) : Normal (switched M) :=
  ⟨switch_sign hm, switch_row hn hm, by rw [switch_T]; exact switch_row hn (transSign hm)⟩

theorem switch_energy (hm : IsSignMatrix M) : energy (switched M) = energy M := by
  have hs (i j : Fin n) : corr (switched M) i j ^ 2 = corr M i j ^ 2 := by
    rw [switch_corr]
    rcases phase_sign M i with a|a <;> rcases phase_sign M j with b|b <;>
      rw [a,b] <;> ring
  have t := trace_energy (switch_sign hm)
  simp_rw [hs] at t
  rw [trace_energy hm] at t
  exact (add_left_cancel t).symm

theorem cost_dvd (hm : Normal M) (i j : Fin n) : 8 ∣ cost M i j := by
  obtain ⟨k,hk⟩ := hm.row i j
  unfold cost
  rw [hk]
  exact ⟨2*k^2 + k,by ring⟩

theorem energy_dvd (hm : Normal M) : 16 ∣ energy M := by
  suffices h : ∀ S : Finset (Fin n), 16 ∣ ∑ i ∈ S, ∑ j ∈ S, cost M i j from h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, cost_diag hm.sign, zero_add]
    simp_rw [sum_insert hi]
    rw [sum_add_distrib,← add_assoc]
    apply dvd_add _ ih
    have same : ∑ j ∈ S, cost M j i = ∑ j ∈ S, cost M i j :=
      sum_congr rfl fun j _ => cost_symm M j i
    rw [same]
    have h8 : 8 ∣ ∑ j ∈ S, cost M i j := Finset.dvd_sum fun j _ => cost_dvd hm i j
    omega

end LeapsInBounds.Proofs.HadamardGap
