module
public import LeapsInBounds.Proofs.HadamardGapProjection
public import LeapsInBounds.Proofs.HadamardGapSwitch

/-!
# A lower bound for the excess of any sign matrix of the given order

For each possible number b of irregular columns, either the rows are too
sparse for the residual to be nonzero, or we can sum the estimates for the
irregular rows. Transpose first so at least b rows are irregular.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardGap
open LeapsInBounds.HadamardMaxdet Matrix Finset
set_option maxHeartbeats 900000

def valid (n L K : ℕ) : Prop :=
  L ≤ 8*n ∧ 2*(n:ℤ) - 1 + (L-1:ℤ) < ((K:ℤ)+1)^2 ∧
  ∀ b : Fin (L / 8 + 1), 0 < b.val →
    (L-1:ℤ) * allowance n b K < 8 * ((max b.val 4:ℕ):ℤ) * scaleFactor n b ∧
    (b.val < 4 → 3 * allowance n b K < scaleFactor n b)

instance (n L K : ℕ) : Decidable (valid n L K) := by unfold valid; infer_instance

theorem lower_oriented {n L K : ℕ} {A : Mat n}
    (hn : 2 ≤ n) (h : Normal A) (horder : defects Aᵀ ≤ defects A)
    (hp : 0 < energy A) (certificate : valid n L K) : (L:ℤ) ≤ energy A := by
  by_contra! hlow
  obtain ⟨large,cap,each⟩ := certificate
  have hs : energy A < 8 * (n:ℤ) := by omega
  have hK : 2 * (n:ℤ) - 1 + energy A < ((K:ℤ)+1)^2 := by omega
  have he := energy_eq h.sign
  have hp' := some_bad (A:=Aᵀ) (by omega)
  have hb := defect_floor h.swap
  rw [he] at hb
  obtain ⟨threshold,small⟩ := each ⟨defects Aᵀ,by omega⟩ hp'
  change (L-1:ℤ) * allowance n (defects Aᵀ) K <
    8 * ((max (defects Aᵀ) 4:ℕ):ℤ) * scaleFactor n (defects Aᵀ) at threshold
  have ha := allowance_nonneg h hp K
  have h4 : 4 ≤ defects A := by
    by_contra! hlt
    have hh := sparse_rows h hn hp hs hK
    have hlt' : defects Aᵀ < 4 := by omega
    have h3 : (defects A:ℤ) ≤ 3 := by omega
    exact (not_lt_of_ge (hh.trans (mul_le_mul_of_nonneg_right h3 ha))) (small hlt')
  have bound := many_rows h hn hp hs hK
  have cr : ((max (defects Aᵀ) 4:ℕ):ℤ) ≤ defects A := by exact_mod_cast max_le horder h4
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cr (by decide : (0:ℤ) ≤ 8))
    (factor_nonneg hn h hs).le
  apply (not_le.mpr threshold)
  rw [mul_comm ((L:ℤ)-1)]
  exact hh.trans (bound.trans (mul_le_mul_of_nonneg_left (by omega) ha))

theorem lower {n L K : ℕ} (hn : 2 ≤ n) (hmod : n%4=1)
    (ns : ∀ z : ℤ, z ^ 2 ≠ 2 * (n:ℤ) - 1)
    (cert : valid n L K) (M : Mat n) (hM : IsSignMatrix M) :
    (16:ℤ) * (((L + 15) / 16 : ℕ):ℤ) ≤ energy M := by
  have h := switch_normal hmod hM
  have hp := pos_energy h (by omega) ns
  have he := energy_eq h.sign
  have bound : (L:ℤ) ≤ energy (switched M) := by
    rcases le_total (defects (switched M)ᵀ) (defects (switched M)) with h₁|h₁
    · exact lower_oriented hn h h₁ hp cert
    · rw [← he]
      exact lower_oriented hn h.swap (by rwa [transpose_transpose]) (by omega) cert
  rw [←switch_energy hM]
  have hd := energy_dvd h
  omega

theorem nonsquare (n j : ℕ) (h₁ : j^2 < 2*n-1) (h₂ : 2*n-1 < (j+1)^2) :
    ∀ z : ℤ, z ^ 2 ≠ 2 * (n:ℤ) - 1 := by
  have hn : 1 ≤ n := by omega
  have c : ((2*n-1:ℕ):ℤ) = 2*(n:ℤ)-1 := by omega
  intro z hz
  have he : z.natAbs ^ 2 = 2*n-1 := by
    have h : (z.natAbs : ℤ)^2 = ((2*n-1:ℕ):ℤ) := by
      rw [Int.natCast_natAbs,sq_abs,hz,c]
    exact_mod_cast h
  by_cases h : z.natAbs ≤ j
  · have hle := Nat.pow_le_pow_left h 2
    omega
  · have hle := Nat.pow_le_pow_left (show j+1 ≤ z.natAbs by omega) 2
    omega

end LeapsInBounds.Proofs.HadamardGap
