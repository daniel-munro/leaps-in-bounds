module

public import LeapsInBounds.Statements.NonOverlappingCode
import all LeapsInBounds.Proofs.NonOverlappingBlackburn
import LeapsInBounds.Proofs.NonOverlappingDecomposition
import all LeapsInBounds.Proofs.NonOverlappingLedger
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mass left in the last row and column

In Blackburn's normalization one side has mass 1 and any positive last
term faces a side with mass 1. The 2nd and 3rd coefficients are at most 1.
For n ≥ 30 even discarding the corner altogether leaves enough mass.
-/

noncomputable section
namespace LeapsInBounds.Proofs.WordTails
open Finset LeapsInBounds.NonOverlappingCode
open LeapsInBounds.Proofs.NonOverlappingDecomposition
open LeapsInBounds.Proofs.NonOverlappingBlackburn

set_option maxHeartbeats 1500000

def available (n : ℕ) (A : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 (n-1), edgeWt n j * (A j * ρ^j)

theorem mass_identity {n : ℕ} (hn : 8 ≤ n) (A : ℕ → ℝ) (ρ : ℝ) (h1 : A 1 = 1) :
    available n A ρ = 2 * polyP n A ρ - 2*ρ - A 2 * ρ^2 - 2*A 3 * ρ^3 -
      2 * (A (n-1) * ρ^(n-1)) := by
  have one (j : ℕ) (hj : j ∈ Icc 1 (n-1)) :
      (∑ i ∈ Icc 1 (n-1), if i = j then A i * ρ^i else 0) = A j * ρ^j := by
    rw [sum_eq_single_of_mem _ hj]
    · simp
    · intro i _ hi
      simp [hi]
  have h : available n A ρ =
      2 * polyP n A ρ -
      2 * (∑ i ∈ Icc 1 (n-1), if i = 1 then A i * ρ^i else 0) -
      (∑ i ∈ Icc 1 (n-1), if i = 2 then A i * ρ^i else 0) -
      2 * (∑ i ∈ Icc 1 (n-1), if i = 3 then A i * ρ^i else 0) -
      2 * (∑ i ∈ Icc 1 (n-1), if i = n-1 then A i * ρ^i else 0) := by
    unfold available polyP
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Icc] at hi
    unfold edgeWt
    split_ifs <;> first | omega | ring
  rw [h, one 1 (mem_Icc.mpr (by omega)), one 2 (mem_Icc.mpr (by omega)),
    one 3 (mem_Icc.mpr (by omega)), one (n-1) (mem_Icc.mpr (by omega)), h1]
  ring

theorem mass_lower {n : ℕ} (hn : 8 ≤ n) {A : ℕ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hcap : ρ ≤ 15/29)
    (h1 : A 1 = 1) (h2 : A 2 ≤ 1) (h3 : A 3 ≤ 1)
    (hfull : polyP n A ρ = 1) (hlast : A (n-1) * ρ^n ≤ 2*ρ-1) :
    ρ^2 ≤ available n A ρ := by
  rw [mass_identity hn A ρ h1, hfull]
  have ht : A (n-1) * ρ^(n-1) ≤ 1/15 := by
    apply le_of_mul_le_mul_right _ hρ
    rw [mul_assoc, ← pow_succ, show n-1+1 = n by omega]
    linarith
  have hsq : ρ^2 ≤ (15/29 : ℝ)^2 := pow_le_pow_left₀ hρ.le hcap 2
  have hcu : ρ^3 ≤ (15/29 : ℝ)^3 := pow_le_pow_left₀ hρ.le hcap 3
  linarith [mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ.le 2),
    mul_le_mul_of_nonneg_right h3 (pow_nonneg hρ.le 3)]

theorem lower_edge {n : ℕ} (hn : 8 ≤ n) {A B : ℕ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hcap : ρ ≤ 15/29) (hb : 0 ≤ B (n-1))
    (h1 : A 1 = 1) (h2 : A 2 ≤ 1) (h3 : A 3 ≤ 1)
    (hfull : B (n-1) = 0 ∨ polyP n A ρ = 1) (hlast : A (n-1) * ρ^n ≤ 2*ρ-1) :
    ρ * ρ^n * B (n-1) ≤ B (n-1) * ρ^(n-1) * available n A ρ := by
  rcases hfull with hzero | heq
  · simp [hzero]
  have h := mul_le_mul_of_nonneg_left (mass_lower hn hρ hcap h1 h2 h3 heq hlast)
    (mul_nonneg hb (pow_nonneg hρ.le (n-1)))
  refine le_trans (le_of_eq ?_) h
  rw [mul_assoc (B (n-1)), ← pow_add, show n-1+2 = n+1 by omega, pow_succ]
  ring

theorem ends {n : ℕ} (hn : 8 ≤ n) {L R : ℕ → ℝ}
    (hL : ∀ i, 0 ≤ L i) (hR : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (recLR : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i =
      ∑ j ∈ Icc 1 (i - 1), L j * R (i - j))
    {ρ : ℝ} (hρ : 0 < ρ) (hcap : ρ ≤ 15/29)
    (hLρ : polyP n L ρ = 1) (hnorm : L (n-1) = 0 ∨ polyP n R ρ = 1)
    (hb : ρ^n * (L (n-1) + R (n-1)) ≤ 2*ρ-1) :
    ρ * (ρ^n * (L (n-1) + R (n-1))) ≤
      (∑ j ∈ Icc 1 (n-1), edgeWt n j * (L (n-1) * R j * ρ^(n-1+j))) +
      (∑ i ∈ Icc 1 (n-1), edgeWt n i * (L i * R (n-1) * ρ^(i+(n-1)))) := by
  have h2 : L 2 + R 2 = 1 := by
    have h := recLR 2 (by omega) (by omega)
    norm_num [hL1, hR1] at h
    exact h
  have h3 : L 3 + R 3 = 1 := by
    have h := recLR 3 (by omega) (by omega)
    rw [show Icc 1 (3-1) = ({1,2} : Finset ℕ) by decide,
      sum_pair (by decide)] at h
    norm_num [hL1, hR1] at h
    linarith
  have hle := lower_edge (A := R) (B := L) hn hρ hcap (hL _) hR1
    (by linarith [hL 2]) (by linarith [hL 3]) hnorm
    (by linarith [mul_nonneg (hL (n-1)) (pow_nonneg hρ.le n)])
  have hre := lower_edge (A := L) (B := R) hn hρ hcap (hR _) hL1
    (by linarith [hR 2]) (by linarith [hR 3]) (.inr hLρ)
    (by linarith [mul_nonneg (hR (n-1)) (pow_nonneg hρ.le n)])
  have hh := add_le_add hle hre
  refine le_trans (le_of_eq (by ring)) (le_trans hh (le_of_eq ?_))
  unfold available
  rw [mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [pow_add]
    ring

end LeapsInBounds.Proofs.WordTails
