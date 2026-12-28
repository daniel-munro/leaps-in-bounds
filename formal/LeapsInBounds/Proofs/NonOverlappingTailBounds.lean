module

public import LeapsInBounds.Statements.NonOverlappingCode
import all LeapsInBounds.Proofs.NonOverlappingBlackburn
import LeapsInBounds.Proofs.NonOverlappingDecomposition
import all LeapsInBounds.Proofs.NonOverlappingLedger
import all LeapsInBounds.Proofs.NonOverlappingEnds
import all LeapsInBounds.Proofs.NonOverlappingInterior
import all LeapsInBounds.Proofs.NonOverlappingTangent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bounds for binary non-overlapping codes of lengths 30 through 35

Combining the reserved boundary with the interior charge gives
(2+ρ)mρ^n ≤ 2(2ρ-1). The rational tangents yield explicit integer bounds.
The initial reduction to a normalized root follows the earlier repository proof
NonOverlappingBlackburn.lean (MIT, copyright 2025 Daniel Munro).
Manas Agarwal with OpenAI Codex.
-/

noncomputable section
namespace LeapsInBounds.Proofs.WordTails
open Finset LeapsInBounds.NonOverlappingCode
open LeapsInBounds.Proofs.NonOverlappingDecomposition
open LeapsInBounds.Proofs.NonOverlappingBlackburn

set_option maxHeartbeats 1500000

theorem strengthened_root {n : ℕ} (hn : 8 ≤ n) {L R : ℕ → ℝ}
    (hL_nn : ∀ i, 0 ≤ L i) (hR_nn : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (hrec : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i = ∑ j ∈ Finset.Icc 1 (i - 1), L j * R (i - j))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hcap : ρ ≤ 15/29) (hρ_gt : (1 : ℝ) / 2 < ρ)
    (hLρ : polyP n L ρ = 1) (hnorm : L (n - 1) = 0 ∨ polyP n R ρ = 1) :
    let u := totalM n L R * ρ ^ n
    (2 + ρ) * u ≤ 2 * (2*ρ - 1) := by
  intro u
  set b := ρ ^ n * (L (n - 1) + R (n - 1))

  have hb_le_u : b ≤ u := by
    have hle : L (n - 1) + R (n - 1) ≤ totalM n L R := by
      unfold totalM
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hn1_mem : n - 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hne : (1 : ℕ) ≠ n - 1 := by omega
      have hpair : ({1, n - 1} : Finset ℕ) ⊆ Finset.Icc 1 (n - 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair
        (f := fun j => L j * R (n - j)) (fun j _ _ => mul_nonneg (hL_nn j) (hR_nn _))
      rw [Finset.sum_pair hne] at hsum
      have hsub : n - (n - 1) = 1 := by omega
      rw [hsub, hL1, hR1, one_mul, mul_one] at hsum
      linarith
    dsimp [b, u]
    nlinarith [pow_nonneg hρ_pos.le n]
  have hid : u + tailT n L R ρ = 2*ρ-1 := by
    have hh := poly_identity (by omega) hL1 hR1 hrec ρ
    rw [hLρ] at hh
    dsimp [u]
    linarith
  have hb : b ≤ 2*ρ-1 := by
    linarith [tailT_nonneg n hL_nn hR_nn hρ_pos.le]
  have hind := charge_interior (by omega) hL_nn hR_nn hL1 hR1 hrec hρ_gt.le
  have he := ends hn hL_nn hR_nn hL1 hR1 hrec hρ_pos hcap hLρ hnorm hb
  have hbudget := allocation hn (fun i j => L i * R j * ρ^(i+j))
    (fun i j => mul_nonneg (mul_nonneg (hL_nn i) (hR_nn j)) (pow_nonneg hρ_pos.le _))
  have hgain : ρ*(u-b) + ρ*b ≤ 2 * tailT n L R ρ := by
    have h := add_le_add hind he
    exact le_trans h (by rw [← add_assoc]; exact hbudget)
  linarith only [hgain,hid]

theorem upper_tangent (n B : ℕ) (t : ℝ) (hn30 : 30 ≤ n) (hr : 0 < point n t)
    (ht : 10*point n t <
      (n : ℝ)*(2+t)^2 * (point n t)^n * ((B+1 : ℕ) : ℝ)) :
    UpperBound n B := by
  have hn : 4 ≤ n := by omega
  intro C hC
  by_contra hgt
  push Not at hgt
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l, r, hl1, hr1, hrec, hcard⟩ := exists_lr_decomposition (by omega) hC hne
  let L0 : ℕ → ℝ := fun i => (l i : ℝ)
  let R0 : ℕ → ℝ := fun i => (r i : ℝ)
  have hL0_nn : ∀ i, 0 ≤ L0 i := fun i => Nat.cast_nonneg _
  have hR0_nn : ∀ i, 0 ≤ R0 i := fun i => Nat.cast_nonneg _
  have hL01 : L0 1 = 1 := by simp [L0, hl1]
  have hR01 : R0 1 = 1 := by simp [R0, hr1]
  have hrec0 : ∀ i, 2 ≤ i → i ≤ n - 1 → L0 i + R0 i = ∑ j ∈ Finset.Icc 1 (i - 1), L0 j * R0 (i - j) := by
    intro i hi1 hi2
    have := hrec i hi1 hi2
    dsimp only [L0, R0]
    exact_mod_cast this
  obtain ⟨L, R, ρ, hL_nn, hR_nn, hL1, hR1, hrec', hMeq, hρ_pos, hρ_le1, hLρ, hRρ, hnorm⟩ :=
    exists_normalized_root hn hL0_nn hR0_nn hL01 hR01 hrec0
  have hm_ge : ((B + 1 : ℕ) : ℝ) ≤ totalM n L R := by
    rw [hMeq]
    have hnat : B + 1 ≤ ∑ j ∈ Finset.Icc 1 (n - 1), l j * r (n - j) := by omega
    have hcast : ((B + 1 : ℕ) : ℝ) ≤ ((∑ j ∈ Finset.Icc 1 (n - 1), l j * r (n - j) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [totalM, L0, R0] using hcast
  have hm_pos : 0 < totalM n L R := by
    have : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    linarith
  obtain ⟨hρ_gt, hρ_le⟩ := lemma8 hn hL_nn hR_nn hL1 hR1 hrec' hρ_pos hLρ hRρ hm_pos
  have hcap : ρ ≤ 15/29 := by
    have h30 : (30 : ℝ) ≤ (n:ℝ) := by exact_mod_cast hn30
    apply hρ_le.trans
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h := strengthened_root (by omega) hL_nn hR_nn hL1 hR1 hrec' hρ_pos hcap hρ_gt hLρ hnorm
  have hB := tangent_bound hn30 hρ_pos h hr
  have hcoef : 0 ≤ (n : ℝ)*(2+t)^2 * (point n t)^n := by positivity
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hm_ge hcoef).trans hB)) ht

public theorem upper_30 : UpperBound 30 10639464 :=
  upper_tangent 30 10639464 (1616/3125) (by decide) (by norm_num [point]) (by norm_num [point])

public theorem upper_31 : UpperBound 31 20585863 :=
  upper_tangent 31 20585863 (2582767/5000000) (by decide) (by norm_num [point]) (by norm_num [point])

public theorem upper_32 : UpperBound 32 39873037 :=
  upper_tangent 32 39873037 (516023/1000000) (by decide) (by norm_num [point]) (by norm_num [point])

public theorem upper_33 : UpperBound 33 77307537 :=
  upper_tangent 33 77307537 (1031051/2000000) (by decide) (by norm_num [point]) (by norm_num [point])

public theorem upper_34 : UpperBound 34 150027411 :=
  upper_tangent 34 150027411 (257529/500000) (by decide) (by norm_num [point]) (by norm_num [point])

public theorem upper_35 : UpperBound 35 291408279 :=
  upper_tangent 35 291408279 (2573089/5000000) (by decide) (by norm_num [point]) (by norm_num [point])

end LeapsInBounds.Proofs.WordTails
