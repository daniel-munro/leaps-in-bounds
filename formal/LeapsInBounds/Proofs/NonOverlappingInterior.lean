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
# Exact charge of the interior pairs

The growth and local inequalities and the evaluation of the left hand sum
are adapted from the proof of lemma11 in NonOverlappingBlackburn.lean
(MIT, copyright 2025 Daniel Munro). We retain the exact index ranges on
the right instead of enlarging them to two whole diagonals.
-/

noncomputable section
namespace LeapsInBounds.Proofs.WordTails
open Finset LeapsInBounds.NonOverlappingCode
open LeapsInBounds.Proofs.NonOverlappingDecomposition
open LeapsInBounds.Proofs.NonOverlappingBlackburn

set_option maxHeartbeats 1500000

theorem charge_interior {n : ℕ} (hn : 4 ≤ n) {L R : ℕ → ℝ}
    (hL_nn : ∀ i, 0 ≤ L i) (hR_nn : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (hrec : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i = ∑ j ∈ Finset.Icc 1 (i - 1), L j * R (i - j))
    {ρ : ℝ} (hρ : (1 : ℝ) / 2 ≤ ρ) :
    let b := ρ ^ n * (L (n - 1) + R (n - 1))
    ρ * (totalM n L R * ρ ^ n - b) ≤ interior n (fun i j => L i * R j * ρ^(i+j)) := by
  intro b
  have hρ_pos : 0 < ρ := by linarith
  -- Growth inequality: (L (i + 1) + R (i + 1)) ≥ L i + R i for 2 ≤ i ≤ n - 2
  have hgrow : ∀ i, 2 ≤ i → i ≤ n - 2 → L i + R i ≤ L (i + 1) + R (i + 1) := by
    intro i hi1 hi2
    rw [hrec (i + 1) (by omega) (by omega)]
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hi_mem : i ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hne : (1 : ℕ) ≠ i := by omega
    have hpair : ({1, i} : Finset ℕ) ⊆ Finset.Icc 1 i := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair (f := fun j => L j * R (i + 1 - j))
      (fun j _ _ => mul_nonneg (hL_nn j) (hR_nn _))
    rw [Finset.sum_pair hne] at hle
    have hsub1 : i + 1 - 1 = i := by omega
    have hsub2 : i + 1 - i = 1 := by omega
    rw [hsub1, hsub2, hL1, hR1, one_mul, mul_one] at hle
    simp only [Nat.add_sub_cancel]
    linarith
  -- Apply Lemma 10 to v_i = (L i * ρ^i, R i * ρ^i) for each i ∈ Icc 2 (n - 2)
  have hstep : ∀ i ∈ Finset.Icc 2 (n - 2),
      ρ * (L i * R (n - i) + R i * L (n - i)) * ρ ^ n ≤
      (L (i + 1) * R (n - i) + R (i + 1) * L (n - i)) * ρ ^ (n + 1) +
      (L i * R (n - i + 1) + R i * L (n - i + 1)) * ρ ^ (n + 1) +
      2 * (L (i + 1) * R (n - i + 1) + R (i + 1) * L (n - i + 1)) * ρ ^ (n + 2) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hgi := hgrow i hi.1 hi.2
    have hgj := hgrow (n - i) (by omega) (by omega)
    have hv : ρ * (L i * ρ ^ i + R i * ρ ^ i) ≤ L (i + 1) * ρ ^ (i + 1) + R (i + 1) * ρ ^ (i + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hgi (mul_nonneg hρ_pos.le (pow_nonneg hρ_pos.le i))
      rw [pow_succ]; linarith
    have hw : ρ * (L (n - i) * ρ ^ (n - i) + R (n - i) * ρ ^ (n - i)) ≤
        L (n - i + 1) * ρ ^ (n - i + 1) + R (n - i + 1) * ρ ^ (n - i + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hgj (mul_nonneg hρ_pos.le (pow_nonneg hρ_pos.le (n - i)))
      rw [pow_succ]; linarith
    have h10 := lemma10 hρ
      (mul_nonneg (hL_nn i) (pow_nonneg hρ_pos.le i))
      (mul_nonneg (hR_nn i) (pow_nonneg hρ_pos.le i))
      (mul_nonneg (hL_nn (i + 1)) (pow_nonneg hρ_pos.le (i + 1)))
      (mul_nonneg (hR_nn (i + 1)) (pow_nonneg hρ_pos.le (i + 1)))
      (mul_nonneg (hL_nn (n - i)) (pow_nonneg hρ_pos.le (n - i)))
      (mul_nonneg (hR_nn (n - i)) (pow_nonneg hρ_pos.le (n - i)))
      (mul_nonneg (hL_nn (n - i + 1)) (pow_nonneg hρ_pos.le (n - i + 1)))
      (mul_nonneg (hR_nn (n - i + 1)) (pow_nonneg hρ_pos.le (n - i + 1)))
      hv hw
    have hp0 : ρ ^ i * ρ ^ (n - i) = ρ ^ n := by rw [← pow_add]; congr 1; omega
    have hp1 : ρ ^ (i + 1) * ρ ^ (n - i) = ρ ^ (n + 1) := by rw [← pow_add]; congr 1; omega
    have hp2 : ρ ^ i * ρ ^ (n - i + 1) = ρ ^ (n + 1) := by rw [← pow_add]; congr 1; omega
    have hp3 : ρ ^ (i + 1) * ρ ^ (n - i + 1) = ρ ^ (n + 2) := by rw [← pow_add]; congr 1; omega
    calc ρ * (L i * R (n - i) + R i * L (n - i)) * ρ ^ n
        = ρ * (L i * ρ ^ i * (R (n - i) * ρ ^ (n - i)) + R i * ρ ^ i * (L (n - i) * ρ ^ (n - i))) := by
          rw [← hp0]; ring
      _ ≤ _ := h10
      _ = (L (i + 1) * R (n - i) + R (i + 1) * L (n - i)) * (ρ ^ (i + 1) * ρ ^ (n - i)) +
          (L i * R (n - i + 1) + R i * L (n - i + 1)) * (ρ ^ i * ρ ^ (n - i + 1)) +
          2 * (L (i + 1) * R (n - i + 1) + R (i + 1) * L (n - i + 1)) * (ρ ^ (i + 1) * ρ ^ (n - i + 1)) := by ring
      _ = (L (i + 1) * R (n - i) + R (i + 1) * L (n - i)) * ρ ^ (n + 1) +
          (L i * R (n - i + 1) + R i * L (n - i + 1)) * ρ ^ (n + 1) +
          2 * (L (i + 1) * R (n - i + 1) + R (i + 1) * L (n - i + 1)) * ρ ^ (n + 2) := by
          rw [hp1, hp2, hp3]
  -- Sum hstep over i ∈ Icc 2 (n - 2)
  have hsum_step := Finset.sum_le_sum hstep
  -- LHS sum = 2 * ρ * (totalM n L R * ρ^n - b)
  have hlhs :
      (∑ i ∈ Finset.Icc 2 (n - 2), ρ * (L i * R (n - i) + R i * L (n - i)) * ρ ^ n) =
      2 * ρ * (totalM n L R * ρ ^ n - b) := by
    have hmid_eq : ∑ i ∈ Finset.Icc 2 (n - 2), L i * R (n - i) =
        totalM n L R - (L (n - 1) + R (n - 1)) := by
      unfold totalM
      have hset : Finset.Icc 1 (n - 1) = insert 1 (insert (n - 1) (Finset.Icc 2 (n - 2))) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot1 : (1 : ℕ) ∉ insert (n - 1) (Finset.Icc 2 (n - 2)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : n - 1 ∉ Finset.Icc 2 (n - 2) := by simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
      have hsub1 : n - (n - 1) = 1 := by omega
      rw [hsub1, hL1, hR1, one_mul, mul_one]; ring
    have hmid_sw : ∑ i ∈ Finset.Icc 2 (n - 2), R i * L (n - i) =
        ∑ i ∈ Finset.Icc 2 (n - 2), L i * R (n - i) := by
      refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 heq; rw [Finset.mem_Icc] at hi1 hi2; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; rw [Finset.mem_Icc] at hi
        have hsub : n - (n - i) = i := by omega
        rw [hsub, mul_comm]
    have hdist : ∑ i ∈ Finset.Icc 2 (n - 2), ρ * (L i * R (n - i) + R i * L (n - i)) * ρ ^ n =
        ρ * ρ ^ n * ((∑ i ∈ Finset.Icc 2 (n - 2), L i * R (n - i)) +
                     (∑ i ∈ Finset.Icc 2 (n - 2), R i * L (n - i))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdist, hmid_sw, hmid_eq]
    dsimp [b]; ring
  let g : ℕ → ℕ → ℝ := fun i j =>
    L (i+1) * R j * ρ^(n+1) + L i * R (j+1) * ρ^(n+1) +
      2 * (L (i+1) * R (j+1) * ρ^(n+2))
  have hfirst : ∑ i ∈ Icc 2 (n-2), g i (n-i) =
      interior n (fun i j => L i * R j * ρ^(i+j)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Icc] at hi
    dsimp [g]
    rw [show i+1+(n-i) = n+1 by omega, show i+(n-i+1) = n+1 by omega,
      show i+1+(n-i+1) = n+2 by omega]
  have hflip : ∑ i ∈ Icc 2 (n-2), g (n-i) i = ∑ i ∈ Icc 2 (n-2), g i (n-i) := by
    refine sum_bij (fun i _ => n-i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_Icc] at hi ⊢
      omega
    · intro i hi j hj he
      rw [mem_Icc] at hi hj
      omega
    · intro i hi
      rw [mem_Icc] at hi
      exact ⟨n-i, mem_Icc.mpr (by omega), by omega⟩
    · intro i hi
      rw [mem_Icc] at hi
      rw [show n-(n-i) = i by omega]
  have hcharge :
      2 * ρ * (totalM n L R * ρ^n - b) ≤
      (∑ i ∈ Icc 2 (n-2), g i (n-i)) + (∑ i ∈ Icc 2 (n-2), g (n-i) i) := by
    rw [← hlhs, ← sum_add_distrib]
    refine le_trans hsum_step (le_of_eq ?_)
    refine sum_congr rfl fun i _ => ?_
    unfold g
    ring
  rw [hflip, hfirst] at hcharge
  linarith

end LeapsInBounds.Proofs.WordTails
