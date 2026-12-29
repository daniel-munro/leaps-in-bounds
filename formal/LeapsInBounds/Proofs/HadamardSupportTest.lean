module
public import LeapsInBounds.Proofs.HadamardSupport

/-! Arithmetic certificate for the support and incidence bounds.
M is an assumed upper bound for the excess in units of eight. -/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardIncidence
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def budget (n M b s : ℕ) : ℕ :=
  2*n - 1 + 4*M + min (4*M) (8*M - 8*s*(max b (s+1) - 1))

def test (n M : ℕ) : Prop :=
  2*M + 3 < n ∧ M < 72 ∧
  ∀ s : Fin 8, 0 < s.val →
    ∀ b : Fin (M / s.val + 1), 0 < b.val → 4 * b.val ≤ 3 * M →
      s.val * max b.val (s.val+1) ≤ M →
        let K := Nat.sqrt (budget n M b s)
        (budget n M b s : ℤ) < ((K:ℤ)+1)^2 ∧
        (s.val:ℤ) * allowance n b K < scaleFactor n b

instance (n M : ℕ) : Decidable (test n M) := by
  unfold test
  infer_instance

theorem oriented {n M : ℕ} {A : Mat n} (h : Normal A)
    (ho : defects Aᵀ ≤ defects A) (hp : 0 < energy A)
    (hc : test n M) : 8 * (M:ℤ) < energy A := by
  by_contra! he
  obtain ⟨large, upper, checks⟩ := hc
  have hs : energy A < 8 * (n:ℤ) := by omega
  have hb : 0 < defects Aᵀ := some_bad (by rw [energy_eq h.sign]; exact hp)
  have heB := defect_floor h
  have hiB := incidence h hs (by omega)
  let B := univ \ regular A
  have hB : B.card = defects A := card_bad A
  obtain ⟨i,hi,hmin⟩ := exists_min_image B (fun j => (nbr A j).card)
    (card_pos.mp (by omega))
  have hi' := (mem_sdiff.mp hi).2
  let s := (nbr A i).card
  have hpos : 0 < s := by
    obtain ⟨j,hj⟩ := bad_entry h hi'
    have ne : err A i j ≠ 0 := by
      intro z
      rw [z] at hj
      simp at hj
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  have hsize : s+1 ≤ defects A := by
    have hsub : insert i (nbr A i) ⊆ B := insert_subset hi (nbr_subset h i)
    have hnot : i ∉ nbr A i := by simp [nbr,err_diag h.sign]
    have hle := card_le_card hsub
    rwa [card_insert_of_notMem hnot,hB] at hle
  have es : 8 * (s:ℤ) * (defects A:ℤ) ≤ energy A := by
    calc
      _ = ∑ _j ∈ B, 8 * (s:ℤ) := by rw [sum_const,nsmul_eq_mul,hB,mul_comm]
      _ ≤ ∑ j ∈ B, mass A j := by
        apply sum_le_sum
        intro j hj
        have ll : s ≤ (nbr A j).card := hmin j hj
        have hh := nbr_mass h j
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => mass_nn h j)
  have esN : s * defects A ≤ M := by
    have hh : (s:ℤ) * defects A ≤ (M:ℤ) := by linarith
    exact_mod_cast hh
  have small : s < 8 := by
    by_contra! h8
    have hh := Nat.mul_le_mul h8 (show 9 ≤ defects A by omega)
    omega
  have bs : defects Aᵀ ≤ M / s :=
    (Nat.le_div_iff_mul_le hpos).mpr (by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left s ho).trans esN)
  have hmax : max (defects Aᵀ) (s+1) ≤ defects A := max_le ho hsize
  have hsm := (Nat.mul_le_mul_left s hmax).trans esN
  obtain ⟨cap,impossible⟩ := checks ⟨s,small⟩ hpos ⟨defects Aᵀ,Nat.lt_succ_of_le bs⟩ hb
    (show 4 * defects Aᵀ ≤ 3 * M by omega) hsm
  let K := Nat.sqrt (budget n M (defects Aᵀ) s)
  change (budget n M (defects Aᵀ) s:ℤ) < ((K:ℤ)+1)^2 at cap
  change (s:ℤ) * allowance n (defects Aᵀ) K < scaleFactor n (defects Aᵀ) at impossible
  have ht (k : Fin n) : total A k ^ 2 < ((K:ℤ)+1)^2 := by
    have res := residual h (s:=s) hmin k
    have hm := mass_half h k
    have tq := fine_cap h k
    have mp : 8 * (s:ℤ) * (((max (defects Aᵀ) (s+1) - 1:ℕ):ℤ)) ≤
        8 * (s:ℤ) * ((defects A:ℤ) - 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      omega
    have mcast : (↑(8*s*(max (defects Aᵀ) (s+1) - 1):ℕ):ℤ) =
        8 * (s:ℤ) * (((max (defects Aᵀ) (s+1) - 1:ℕ):ℤ)) := by
      simp only [Nat.cast_mul,Nat.cast_ofNat]
    apply lt_of_le_of_lt _ cap
    unfold budget
    omega
  exact not_le.mpr impossible (support_project h (by omega) hs ht hi')

theorem lower {n M : ℕ} (hn : n % 4 = 1)
    (ns : ∀ z : ℤ, z ^ 2 ≠ 2 * (n:ℤ) - 1) (hc : test n M)
    (A : Mat n) (hA : IsSignMatrix A) : 16 * ((M:ℤ) / 2 + 1) ≤ energy A := by
  have h := switch_normal hn hA
  have hp := pos_energy h (by omega) ns
  have he := energy_eq h.sign
  have bound : 8 * (M:ℤ) < energy (switched A) := by
    rcases le_total (defects (switched A)ᵀ) (defects (switched A)) with h₁|h₁
    · exact oriented h h₁ hp hc
    · rw [← he]
      exact oriented h.swap (by rwa [transpose_transpose]) (by omega) hc
  rw [← switch_energy hA]
  have hd := energy_dvd h
  omega

end LeapsInBounds.Proofs.HadamardIncidence
