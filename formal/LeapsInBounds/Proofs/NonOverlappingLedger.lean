module

public import LeapsInBounds.Statements.NonOverlappingCode
import all LeapsInBounds.Proofs.NonOverlappingBlackburn
import LeapsInBounds.Proofs.NonOverlappingDecomposition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Accounting for the end terms in the non-overlap bound

Manas Agarwal with OpenAI Codex. We use Blackburn's method (arXiv:2611.21913)
and the earlier formalization in this repository. The interior terms charge
only two diagonals. On the first diagonal they use only half of the end
entries. The sums below record exactly what remains for the two end terms.
-/

noncomputable section
namespace LeapsInBounds.Proofs.WordTails
open Finset LeapsInBounds.NonOverlappingCode
open LeapsInBounds.Proofs.NonOverlappingDecomposition
open LeapsInBounds.Proofs.NonOverlappingBlackburn

set_option maxHeartbeats 1500000

def interior (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 2 (n-2), (f (i+1) (n-i) + f i (n-i+1) + 2 * f (i+1) (n-i+1))

def edgeWt (n j : ℕ) : ℝ :=
  if j = 2 then 1 else if 4 ≤ j ∧ j ≤ n-2 then 2 else 0

def stripe (n a b i j : ℕ) : Prop :=
  2+a ≤ i ∧ i ≤ n-2+a ∧ i+j = n+a+b

instance (n a b i j : ℕ) : Decidable (stripe n a b i j) := by
  unfold stripe
  infer_instance

theorem stripe_sum (n a b : ℕ) (hn : 8 ≤ n) (ha : a ≤ 1) (hb : b ≤ 1)
    (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ Icc 2 (n-2), f (i+a) (n-i+b)) =
    ∑ i ∈ Icc 1 (n-1), ∑ j ∈ Icc 1 (n-1),
      if stripe n a b i j then f i j else 0 := by
  have h : ∀ i ∈ Icc 1 (n-1),
      (∑ j ∈ Icc 1 (n-1), if stripe n a b i j then f i j else 0) =
      if 2+a ≤ i ∧ i ≤ n-2+a then f i (n+a+b-i) else 0 := by
    intro i hi
    by_cases hi' : 2+a ≤ i ∧ i ≤ n-2+a
    · rw [ite_eq_left hi', sum_eq_single (n+a+b-i)]
      · rw [ite_eq_left (show stripe n a b i (n+a+b-i) from by unfold stripe; omega)]
      · intro j _ hne
        rw [ite_eq_right (show ¬stripe n a b i j from by unfold stripe; omega)]
      · intro hn'
        exfalso
        apply hn'
        rw [mem_Icc]
        omega
    · rw [ite_eq_right hi']
      exact sum_eq_zero fun j _ => ite_eq_right (by unfold stripe; omega)
  rw [sum_congr rfl h, ← sum_filter]
  refine sum_bij (fun i _ => i+a) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro i hi j hj he
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    exact ⟨j-a, mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    rw [mem_Icc] at hi
    rw [show n+a+b-(i+a) = n-i+b by omega]

theorem cell_account {n i j : ℕ} (hn : 8 ≤ n)
    (hi : i ∈ Icc 1 (n-1)) (hj : j ∈ Icc 1 (n-1)) {x : ℝ} (hx : 0 ≤ x) :
    (if stripe n 1 0 i j then x else 0) +
    (if stripe n 0 1 i j then x else 0) +
    2 * (if stripe n 1 1 i j then x else 0) +
    (if i = n-1 then edgeWt n j * x else 0) +
    (if j = n-1 then edgeWt n i * x else 0) ≤
    2 * (if n < i+j then x else 0) := by
  rw [mem_Icc] at hi hj
  by_cases h : i = n-1
  · rw [ite_eq_left h]
    unfold stripe edgeWt
    split_ifs <;> first | omega | linarith
  by_cases k : j = n-1
  · rw [ite_eq_right h, ite_eq_left k]
    unfold stripe edgeWt
    split_ifs <;> first | omega | linarith
  rw [ite_eq_right h, ite_eq_right k]
  unfold stripe
  split_ifs <;> first | omega | linarith

theorem allocation {n : ℕ} (hn : 8 ≤ n) (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    interior n f +
      (∑ j ∈ Icc 1 (n-1), edgeWt n j * f (n-1) j) +
      (∑ i ∈ Icc 1 (n-1), edgeWt n i * f i (n-1)) ≤
    2 * ∑ i ∈ Icc 1 (n-1), ∑ j ∈ Icc 1 (n-1),
      if n < i+j then f i j else 0 := by
  have hmem : n-1 ∈ Icc 1 (n-1) := mem_Icc.mpr (by omega)
  have left :
      (∑ j ∈ Icc 1 (n-1), edgeWt n j * f (n-1) j) =
      ∑ i ∈ Icc 1 (n-1), ∑ j ∈ Icc 1 (n-1),
        if i = n-1 then edgeWt n j * f i j else 0 := by
    symm
    rw [sum_eq_single_of_mem _ hmem]
    · simp
    · intro i _ hne
      simp [hne]
  have right :
      (∑ i ∈ Icc 1 (n-1), edgeWt n i * f i (n-1)) =
      ∑ i ∈ Icc 1 (n-1), ∑ j ∈ Icc 1 (n-1),
        if j = n-1 then edgeWt n i * f i j else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem _ hmem]
    · simp
    · intro j _ hne
      simp [hne]
  unfold interior
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, left, right]
  have h1 := stripe_sum n 1 0 hn (by decide) (by decide) f
  have h2 := stripe_sum n 0 1 hn (by decide) (by decide) f
  simp only [Nat.add_zero] at h1 h2
  rw [h1, h2, stripe_sum n 1 1 hn (by decide) (by decide) f]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => cell_account hn hi hj (hf i j)

end LeapsInBounds.Proofs.WordTails
