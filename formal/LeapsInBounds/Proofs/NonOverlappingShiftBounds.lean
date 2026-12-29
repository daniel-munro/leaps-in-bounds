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
# Improved binary non-overlapping code bounds at lengths 30 through 35

Combining the shift by three with the joint estimate for the last
row and column gives (2 + ρ + 2ρ^6) m ρ^n ≤ 2(2ρ - 1).
The first two tail diagonals and a portion of the last row and column
are already used in the previous proof. We charge the pairs with both
indices at least five to diagonals n+3 and n+6 outside the two last lines.
Estimating the lost corner jointly lets the last lines pay for the
four omitted pairs at each end. Finally we linearize the sixth power
at t and use a rational tangent.
The root reduction and tangent argument are adapted from
the end-term, ledger, interior and tangent proofs by Manas Agarwal
and the Blackburn formalization (MIT, copyright 2025 Daniel Munro).
-/

noncomputable section
namespace LeapsInBounds.Proofs.WordShift
open Finset LeapsInBounds.NonOverlappingCode
open LeapsInBounds.Proofs.NonOverlappingDecomposition
open LeapsInBounds.Proofs.NonOverlappingBlackburn
open LeapsInBounds.Proofs.WordTails

set_option maxHeartbeats 1800000

/-! ## Cell accounting for the two additional diagonals -/

def band (n a b i j : ℕ) : Prop :=
  5+a ≤ i ∧ i ≤ n-5+a ∧ i+j = n+a+b

instance (n a b i j : ℕ) : Decidable (band n a b i j) := by
  unfold band
  infer_instance

theorem band_sum (n a b : ℕ) (hn : 12 ≤ n) (ha : a ≤ 3) (hb : b ≤ 3)
    (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ Icc 5 (n-5), f (i+a) (n-i+b)) =
    ∑ i ∈ Icc 1 (n-1), ∑ j ∈ Icc 1 (n-1),
      if band n a b i j then f i j else 0 := by
  have h : ∀ i ∈ Icc 1 (n-1),
      (∑ j ∈ Icc 1 (n-1), if band n a b i j then f i j else 0) =
      if 5+a ≤ i ∧ i ≤ n-5+a then f i (n+a+b-i) else 0 := by
    intro i hi
    by_cases hi' : 5+a ≤ i ∧ i ≤ n-5+a
    · rw [ite_eq_left hi', sum_eq_single (n+a+b-i)]
      · rw [ite_eq_left (show band n a b i (n+a+b-i) from by unfold band; omega)]
      · intro j _ hne
        rw [ite_eq_right (show ¬band n a b i j from by unfold band; omega)]
      · intro hn'
        exfalso
        apply hn'
        rw [mem_Icc]
        omega
    · rw [ite_eq_right hi']
      exact sum_eq_zero fun j _ => ite_eq_right (by unfold band; omega)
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

def extra (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 5 (n-5), (f (i+3) (n-i) + f i (n-i+3) + 2 * f (i+3) (n-i+3))

theorem extended_cell {n i j : ℕ} (hn : 12 ≤ n)
    (hi : i ∈ Icc 1 (n-1)) (hj : j ∈ Icc 1 (n-1)) {x : ℝ} (hx : 0 ≤ x) :
    (if stripe n 1 0 i j then x else 0) +
    (if stripe n 0 1 i j then x else 0) +
    2 * (if stripe n 1 1 i j then x else 0) +
    (if i = n-1 then edgeWt n j * x else 0) +
    (if j = n-1 then edgeWt n i * x else 0) +
    ((if band n 3 0 i j then x else 0) +
     (if band n 0 3 i j then x else 0) +
     2 * (if band n 3 3 i j then x else 0)) ≤
    2 * (if n < i+j then x else 0) := by
  rw [mem_Icc] at hi hj
  by_cases h : band n 3 0 i j ∨ band n 0 3 i j ∨ band n 3 3 i j
  · have hi' : i ≠ n-1 := by unfold band at h; omega
    have hj' : j ≠ n-1 := by unfold band at h; omega
    rw [ite_eq_right hi', ite_eq_right hj']
    unfold band at h ⊢
    unfold stripe
    split_ifs <;> first | omega | linarith
  push Not at h
  rw [ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2]
  simpa using cell_account (by omega : 8 ≤ n) (mem_Icc.mpr hi) (mem_Icc.mpr hj) hx

theorem extended_budget {n : ℕ} (hn : 12 ≤ n) (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    interior n f +
      (∑ j ∈ Icc 1 (n-1), edgeWt n j * f (n-1) j) +
      (∑ i ∈ Icc 1 (n-1), edgeWt n i * f i (n-1)) + extra n f ≤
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
  have hn12 := hn
  have hn : 8 ≤ n := by omega
  unfold extra
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have k1 := band_sum n 3 0 hn12 (by decide) (by decide) f
  have k2 := band_sum n 0 3 hn12 (by decide) (by decide) f
  simp only [Nat.add_zero] at k1 k2
  rw [k1, k2, band_sum n 3 3 hn12 (by decide) (by decide) f]
  unfold WordTails.interior
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, left, right]
  have h1 := stripe_sum n 1 0 hn (by decide) (by decide) f
  have h2 := stripe_sum n 0 1 hn (by decide) (by decide) f
  simp only [Nat.add_zero] at h1 h2
  rw [h1, h2, stripe_sum n 1 1 hn (by decide) (by decide) f]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => extended_cell hn12 hi hj (hf i j)

/-! ## Joint bound for the last row and column using 4xy ≤ (x+y)^2 -/

theorem joint_ends {n : ℕ} (hn : 8 ≤ n) {L R : ℕ → ℝ}
    (hL : ∀ i, 0 ≤ L i) (hR : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (recLR : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i =
      ∑ j ∈ Icc 1 (i - 1), L j * R (i - j))
    {ρ : ℝ} (hρ : 0 < ρ) (hcap : ρ ≤ 15/29)
    (hLρ : polyP n L ρ = 1) (hnorm : L (n-1) = 0 ∨ polyP n R ρ = 1)
    (hb : ρ^n * (L (n-1) + R (n-1)) ≤ 2*ρ-1) :
    (ρ + 17/2*ρ^6) * (ρ^n * (L (n-1) + R (n-1))) ≤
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
  let x := L (n-1) * ρ^(n-1)
  let y := R (n-1) * ρ^(n-1)
  have hx : 0 ≤ x := mul_nonneg (hL _) (pow_nonneg hρ.le _)
  have hy : 0 ≤ y := mul_nonneg (hR _) (pow_nonneg hρ.le _)
  have heq : ρ^n * (L (n-1) + R (n-1)) = (x+y)*ρ := by
    dsimp [x,y]
    rw [add_mul, mul_assoc, mul_assoc (R _), ← pow_succ, show n-1+1=n by omega]
    ring
  have hs : x+y ≤ 1/15 := by
    apply le_of_mul_le_mul_right _ hρ
    rw [heq] at hb
    linarith
  let c := 2-2*ρ-ρ^2-2*ρ^3
  have hc : (ρ+17/2*ρ^6)*ρ + 1/15 ≤ c := by
    dsimp [c]
    linarith [pow_le_pow_left₀ hρ.le hcap 2, pow_le_pow_left₀ hρ.le hcap 3, pow_le_pow_left₀ hρ.le hcap 7]
  have hr : x * (c-2*y) ≤ x * available n R ρ := by
    rcases hnorm with hz | hfull
    · simp [x,hz]
    apply mul_le_mul_of_nonneg_left _ hx
    rw [mass_identity hn R ρ hR1,hfull]
    dsimp [c,y]
    linarith [mul_le_mul_of_nonneg_right (show R 2 ≤ 1 by linarith [hL 2]) (pow_nonneg hρ.le 2),
      mul_le_mul_of_nonneg_right (show R 3 ≤ 1 by linarith [hL 3]) (pow_nonneg hρ.le 3)]
  have hl : y * (c-2*x) ≤ y * available n L ρ := by
    apply mul_le_mul_of_nonneg_left _ hy
    rw [mass_identity hn L ρ hL1,hLρ]
    dsimp [c,x]
    linarith [mul_le_mul_of_nonneg_right (show L 2 ≤ 1 by linarith [hR 2]) (pow_nonneg hρ.le 2),
      mul_le_mul_of_nonneg_right (show L 3 ≤ 1 by linarith [hR 3]) (pow_nonneg hρ.le 3)]
  rw [heq]
  have hmain : (ρ+17/2*ρ^6) * ((x+y)*ρ) ≤ x * available n R ρ + y * available n L ρ := by
    linarith only [hr, hl, mul_le_mul_of_nonneg_left hc (add_nonneg hx hy),
      mul_le_mul_of_nonneg_left hs (add_nonneg hx hy), sq_nonneg (x-y)]
  refine hmain.trans (le_of_eq ?_)
  dsimp [x,y]
  unfold available
  rw [mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [pow_add]
    ring

/-! ## Removing four pairs from each end of the central diagonal -/

def pair (L R : ℕ → ℝ) (i j : ℕ) := L i * R j + R i * L j

theorem reflect_sum {n k : ℕ} (g : ℕ → ℕ → ℝ) :
    ∑ i ∈ Icc k (n-k), g (n-i) i = ∑ i ∈ Icc k (n-k), g i (n-i) := by
  refine sum_bij (fun i _ => n-i) ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_Icc] at hi ⊢; omega
  · intro i hi j hj he; rw [mem_Icc] at hi hj; omega
  · intro i hi; rw [mem_Icc] at hi
    exact ⟨n-i, mem_Icc.mpr (by omega), by omega⟩
  · intro i hi; rw [mem_Icc] at hi
    rw [show n-(n-i) = i by omega]

theorem peel {n k : ℕ} (hn : 12 ≤ n) (hk : k ≤ 4) (L R : ℕ → ℝ) :
    (∑ i ∈ Icc k (n-k), L i * R (n-i)) =
    pair L R k (n-k) + ∑ i ∈ Icc (k+1) (n-(k+1)), L i * R (n-i) := by
  have hs : Icc k (n-k) = insert k (insert (n-k) (Icc (k+1) (n-(k+1)))) := by
    ext i; simp only [mem_insert, mem_Icc]; omega
  rw [hs, sum_insert (by simp only [mem_insert,mem_Icc]; omega),
    sum_insert (by simp only [mem_Icc]; omega), show n-(n-k) = k by omega]
  unfold pair
  ring

theorem middle_bounds {n : ℕ} (hn : 12 ≤ n) {L R : ℕ → ℝ}
    (hL_nn : ∀ i, 0 ≤ L i) (hR_nn : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (hrec : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i = ∑ j ∈ Finset.Icc 1 (i - 1), L j * R (i - j)) :
    (totalM n L R - (17/4)*(L (n-1)+R (n-1)) ≤
      ∑ i ∈ Icc 5 (n-5), L i * R (n-i)) ∧
    (∀ i ∈ Icc 5 (n-5), L i + R i ≤ L (i+3) + R (i+3)) := by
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
  have hmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ n-1 → L i + R i ≤ L j + R j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hj'
      exact le_trans (ih (by omega)) (hgrow j (by omega) (by omega))
  refine ⟨?_, fun i hi => ?_⟩
  · have h2 : L 2 + R 2 = 1 := by
      have h := hrec 2 (by omega) (by omega)
      norm_num [hL1, hR1] at h
      exact h
    have h3 : L 3 + R 3 = 1 := by
      have h := hrec 3 (by omega) (by omega)
      rw [show Icc 1 (3-1) = ({1,2} : Finset ℕ) by decide, sum_pair (by decide)] at h
      norm_num [hL1,hR1] at h
      linarith
    have h4 : L 4 + R 4 ≤ 5/4 := by
      have h := hrec 4 (by omega) (by omega)
      rw [show Icc 1 (4-1) = ({1,2,3} : Finset ℕ) by decide,
        sum_insert (by decide), sum_pair (by decide)] at h
      norm_num [hL1,hR1] at h
      nlinarith [sq_nonneg (L 2 - R 2)]
    have hp (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 4) (c : ℝ) (hc : L i + R i ≤ c) :
        pair L R i (n-i) ≤ c * (L (n-1)+R (n-1)) := by
      have hle := hmono (n-i) (n-1) (by omega) (by omega) le_rfl
      unfold pair
      linarith only [mul_le_mul hc hle (add_nonneg (hL_nn _) (hR_nn _))
        ((add_nonneg (hL_nn _) (hR_nn _)).trans hc),
        mul_nonneg (hL_nn i) (hL_nn (n-i)), mul_nonneg (hR_nn i) (hR_nn (n-i))]
    unfold totalM
    rw [peel hn (k:=1) (by decide), peel hn (k:=2) (by decide),
      peel hn (k:=3) (by decide), peel hn (k:=4) (by decide)]
    have hp1 : pair L R 1 (n-1) = L (n-1)+R (n-1) := by unfold pair; rw [hL1,hR1]; ring
    linarith only [hp1, hp 2 (by decide) (by decide) 1 h2.le,
      hp 3 (by decide) (by decide) 1 h3.le, hp 4 (by decide) (by decide) (5/4) h4]
  · rw [mem_Icc] at hi
    exact hmono i (i+3) (by omega) (by omega) (by omega)

/-! ## Blackburn’s local inequality applied three positions ahead -/

theorem shift_three {n : ℕ} (hn : 12 ≤ n) {L R : ℕ → ℝ}
    (hL_nn : ∀ i, 0 ≤ L i) (hR_nn : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (hrec : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i = ∑ j ∈ Finset.Icc 1 (i - 1), L j * R (i - j))
    {ρ : ℝ} (hρ : 0 < ρ) (hcap : ρ ≤ 15/29) :
    2*ρ^6 * (totalM n L R * ρ^n - (17/4)*(ρ^n * (L (n-1)+R (n-1)))) ≤
      extra n (fun i j => L i * R j * ρ^(i+j)) := by
  obtain ⟨hmid,hgrow⟩ := middle_bounds hn hL_nn hR_nn hL1 hR1 hrec
  let g := fun i j => L (i+3) * R j * ρ^(n+3) + L i * R (j+3) * ρ^(n+3) +
    2*(L (i+3) * R (j+3) * ρ^(n+6))
  have local_step (i j : ℕ) (hi : i ∈ Icc 5 (n-5)) (hj : j ∈ Icc 5 (n-5)) :
      2*ρ^(n+6) * (L i * R j + L j * R i) ≤ g i j + g j i := by
    have half (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x/2 := by linarith
    have h := lemma10 (ρ := 1/2) le_rfl
      (hL_nn i) (hR_nn i) (half _ (hL_nn (i+3))) (half _ (hR_nn (i+3)))
      (hL_nn j) (hR_nn j) (half _ (hL_nn (j+3))) (half _ (hR_nn (j+3)))
      (by linarith only [hgrow i hi]) (by linarith only [hgrow j hj])
    have hpow : 2*ρ^(n+6) ≤ ρ^(n+3) := by
      rw [pow_add, pow_add]
      have h6 : ρ^6 = ρ^3 * ρ^3 := by ring
      rw [h6]
      linarith only [mul_le_mul_of_nonneg_left (show 2*ρ^3 ≤ 1 by
        linarith [pow_le_pow_left₀ hρ.le hcap 3]) (show 0 ≤ ρ^n * ρ^3 by positivity)]
    have hcomp := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ L (i+3)*R j + R (i+3)*L j + L i*R (j+3) + R i*L (j+3) from
        add_nonneg (add_nonneg (add_nonneg (mul_nonneg (hL_nn _) (hR_nn _))
          (mul_nonneg (hR_nn _) (hL_nn _))) (mul_nonneg (hL_nn _) (hR_nn _)))
          (mul_nonneg (hR_nn _) (hL_nn _)))
    dsimp [g]
    linarith only [hcomp, mul_le_mul_of_nonneg_left h (pow_nonneg hρ.le (n+6))]
  have hsum := sum_le_sum (s := Icc 5 (n-5)) (fun i hi =>
    local_step i (n-i) hi (by rw [mem_Icc] at hi ⊢; omega))
  rw [← mul_sum, sum_add_distrib, sum_add_distrib,
    reflect_sum (n:=n) (k:=5) (fun i j => L i * R j), reflect_sum g] at hsum
  have heq : extra n (fun i j => L i * R j * ρ^(i+j)) =
      ∑ i ∈ Icc 5 (n-5), g i (n-i) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Icc] at hi
    dsimp [g]
    rw [show i+3+(n-i) = n+3 by omega, show i+(n-i+3) = n+3 by omega,
      show i+3+(n-i+3) = n+6 by omega]
  rw [heq]
  rw [pow_add] at hsum
  linarith only [hsum, mul_le_mul_of_nonneg_left hmid (show 0 ≤ ρ^n * ρ^6 by positivity)]

/-! ## The improved inequality and its rational evaluation -/

theorem shift_root {n : ℕ} (hn : 12 ≤ n) {L R : ℕ → ℝ}
    (hL_nn : ∀ i, 0 ≤ L i) (hR_nn : ∀ i, 0 ≤ R i)
    (hL1 : L 1 = 1) (hR1 : R 1 = 1)
    (hrec : ∀ i, 2 ≤ i → i ≤ n - 1 → L i + R i = ∑ j ∈ Finset.Icc 1 (i - 1), L j * R (i - j))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hcap : ρ ≤ 15/29) (hρ_gt : (1 : ℝ) / 2 < ρ)
    (hLρ : polyP n L ρ = 1) (hnorm : L (n - 1) = 0 ∨ polyP n R ρ = 1) :
    let u := totalM n L R * ρ ^ n
    (2 + ρ + 2*ρ^6) * u ≤ 2 * (2*ρ - 1) := by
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
  have he := joint_ends (by omega) hL_nn hR_nn hL1 hR1 hrec hρ_pos hcap hLρ hnorm hb
  have hbudget := extended_budget hn (fun i j => L i * R j * ρ^(i+j))
    (fun i j => mul_nonneg (mul_nonneg (hL_nn i) (hR_nn j)) (pow_nonneg hρ_pos.le _))
  have hmore := shift_three hn hL_nn hR_nn hL1 hR1 hrec hρ_pos hcap
  have hgain : ρ*(u-b) + (ρ+17/2*ρ^6)*b + 2*ρ^6*(u-17/4*b) ≤ 2 * tailT n L R ρ := by
    exact le_trans (add_le_add (add_le_add hind he) hmore) (by rw [← add_assoc]; exact hbudget)
  linarith only [hgain,hid]

def contact (n : ℕ) (t a b : ℝ) : ℝ :=
  (n : ℝ)*(a+2*b*t-2*b*t^2)/((2*a+b)*((n : ℝ)-1))

theorem tangent {n : ℕ} {ρ m t a b : ℝ} (hn : 30 ≤ n) (hρ : 0 < ρ) (hm : 0 < m)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (ea : a = 2-10*t^6) (eb : b = 1+12*t^5)
    (h : (2+ρ+2*ρ^6)*(m * ρ^n) ≤ 2*(2*ρ-1)) (hr : 0 < contact n t a b) :
    (n : ℝ) * (a+b*t)^2 * (contact n t a b)^n * m ≤ 2*(2*a+b) * contact n t a b := by
  set r := contact n t a b
  have hnR : (30 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n:ℝ)-1 := by linarith
  have eq : (2*a+b) * ((n:ℝ)-1) * r = (n:ℝ)*(a+2*b*t-2*b*t^2) := by
    dsimp [r, contact]
    field_simp
  have hlow : a+b*ρ ≤ 2+ρ+2*ρ^6 := by
    rw [ea,eb]
    apply le_of_mul_le_mul_left _ ht
    have h6 := tangent_power (n:=6) hρ ht
    norm_num at h6
    linarith only [h6]
  have hbase := (mul_le_mul_of_nonneg_right hlow (show 0 ≤ m*ρ^n by positivity)).trans h
  let line := 2*(2*a+b)*ρ-2*(a+2*b*t-2*b*t^2)
  have slope : (a+b*t)^2 * (m * ρ^n) ≤ line := by
    apply le_of_mul_le_mul_left _ (show 0 < a+b*ρ by positivity)
    have hlin := mul_le_mul_of_nonneg_left hbase (sq_nonneg (a+b*t))
    dsimp [line]
    linarith only [hlin, mul_nonneg (show 0 ≤ b*(2*a+b) by positivity) (sq_nonneg (ρ-t))]
  have heq : (n:ℝ) * line = 2*(2*a+b)*((n:ℝ)*ρ-((n:ℝ)-1)*r) := by
    dsimp [line]
    linarith only [eq]
  apply le_of_mul_le_mul_right _ (pow_pos hρ n)
  calc
    _ = ((n:ℝ) * ((a+b*t)^2 * (m * ρ^n))) * r^n := by ring
    _ ≤ ((n:ℝ) * line) * r^n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg n)) (pow_nonneg hr.le _)
    _ = 2*(2*a+b) * (((n:ℝ)*ρ-((n:ℝ)-1)*r)*r^n) := by rw [heq, mul_assoc]
    _ ≤ 2*(2*a+b) * (r*ρ^n) :=
      mul_le_mul_of_nonneg_left (tangent_power hρ hr) (by positivity)
    _ = _ := by ring

theorem code_root {n : ℕ} (hn30 : 30 ≤ n) {C : Finset (Fin n → Fin 2)}
    (hC : IsNonOverlapping C) (hne : C.Nonempty) :
    ∃ ρ : ℝ, 1/2 < ρ ∧ ρ ≤ (n:ℝ)/(2*((n:ℝ)-1)) ∧
      (2+ρ+2*ρ^6)*((C.card:ℝ)*ρ^n) ≤ 2*(2*ρ-1) := by
  have hn : 4 ≤ n := by omega
  have hpos := Finset.card_pos.mpr hne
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
  have hm_ge : ((C.card : ℕ) : ℝ) ≤ totalM n L R := by
    rw [hMeq]
    have hnat : C.card ≤ ∑ j ∈ Finset.Icc 1 (n - 1), l j * r (n - j) := by omega
    have hcast : ((C.card : ℕ) : ℝ) ≤ ((∑ j ∈ Finset.Icc 1 (n - 1), l j * r (n - j) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [totalM, L0, R0] using hcast
  have hm_pos : 0 < totalM n L R := by
    have : (0 : ℝ) < ((C.card : ℕ) : ℝ) := by exact_mod_cast hpos
    linarith
  obtain ⟨hρ_gt, hρ_le⟩ := lemma8 hn hL_nn hR_nn hL1 hR1 hrec' hρ_pos hLρ hRρ hm_pos
  have hcap : ρ ≤ 15/29 := by
    have h30 : (30 : ℝ) ≤ (n:ℝ) := by exact_mod_cast hn30
    apply hρ_le.trans
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h := shift_root (by omega) hL_nn hR_nn hL1 hR1 hrec' hρ_pos hcap hρ_gt hLρ hnorm
  refine ⟨ρ,hρ_gt,hρ_le,le_trans ?_ h⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_ge (by positivity)) (by positivity)

/-- Uniform bound for all lengths at least 30, with the factor 64/81
relative to Levenshtein's bound. The six certificates below keep
the dependence on the root for a sharper finite result. -/
public theorem uniform {n : ℕ} (hn : 30 ≤ n) {C : Finset (Fin n → Fin 2)}
    (hC : IsNonOverlapping C) :
    81 * C.card * n^n ≤ 64 * 2^n * (n-1)^(n-1) := by
  by_cases hne : C.Nonempty
  · obtain ⟨ρ,hρ,hmax,h⟩ := code_root hn hC hne
    have hpos : 0 < ρ := by linarith
    have hnR : (30 : ℝ) ≤ n := by exact_mod_cast hn
    have hn1 : 0 < (n:ℝ)-1 := by linarith
    have hcoef : (81:ℝ)/32 ≤ 2+ρ+2*ρ^6 := by
      linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hρ.le 6]
    have hsmall := (mul_le_mul_of_nonneg_right hcoef
      (show 0 ≤ (C.card:ℝ)*ρ^n by positivity)).trans h
    have hratio : 81 * (C.card:ℝ) ≤ 64 * ((2*ρ-1)/ρ^n) := by
      rw [← mul_div_assoc, le_div_iff₀ (pow_pos hpos _)]
      linarith only [hsmall]
    have hfinal := hratio.trans (mul_le_mul_of_nonneg_left
      (bernoulli_ratio_le (n:=n) (by omega) hρ hmax) (by norm_num : (0:ℝ) ≤ 64))
    have hfrac : 2 * ((n:ℝ)/(2*((n:ℝ)-1))) - 1 = 1/((n:ℝ)-1) := by
      field_simp
      ring
    rw [hfrac, div_pow, div_div_eq_mul_div, ← mul_div_assoc,
      le_div_iff₀ (by positivity : 0 < (n:ℝ)^n), mul_pow] at hfinal
    have hpow : ((n:ℝ)-1)^n = ((n:ℝ)-1)^(n-1)*((n:ℝ)-1) := by
      rw [← pow_succ, show n-1+1=n by omega]
    rw [hpow] at hfinal
    have heq : (1 / ((n:ℝ)-1)) * (2^n * (((n:ℝ)-1)^(n-1) * ((n:ℝ)-1))) =
        2^n * ((n:ℝ)-1)^(n-1) := by field_simp
    rw [heq, ← mul_assoc 64] at hfinal
    have hcast : ((n-1 : ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast] at hfinal
    exact_mod_cast hfinal
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem upper_shift (n B : ℕ) (t a b : ℝ) (hn30 : 30 ≤ n)
    (ht0 : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (ea : a = 2-10*t^6) (eb : b = 1+12*t^5) (hr : 0 < contact n t a b)
    (ht : 2*(2*a+b)*contact n t a b <
      (n : ℝ)*(a+b*t)^2 * (contact n t a b)^n * ((B+1 : ℕ) : ℝ)) :
    UpperBound n B := by
  intro C hC
  by_contra hgt
  push Not at hgt
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨ρ,hρ_gt,_,h⟩ := code_root hn30 hC hne
  have hρ_pos : 0 < ρ := by linarith
  have hm_pos : (0:ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hm_ge : ((B+1:ℕ):ℝ) ≤ C.card := by exact_mod_cast (show B+1 ≤ C.card by omega)
  have hB := tangent hn30 hρ_pos hm_pos ht0 ha hb ea eb h hr
  have hcoef : 0 ≤ (n : ℝ)*(a+b*t)^2 * (contact n t a b)^n := by positivity
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hm_ge hcoef).trans hB)) ht

public theorem upper_30 : UpperBound 30 10480272 :=
  upper_shift 30 10480272 (2585347/5000000) (2-10*(2585347/5000000)^6) (1+12*(2585347/5000000)^5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by norm_num [contact]) (by norm_num [contact])

public theorem upper_31 : UpperBound 31 20279763 :=
  upper_shift 31 20279763 (5165063/10000000) (2-10*(5165063/10000000)^6) (1+12*(5165063/10000000)^5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by norm_num [contact]) (by norm_num [contact])

public theorem upper_32 : UpperBound 32 39283604 :=
  upper_shift 32 39283604 (322487/625000) (2-10*(322487/625000)^6) (1+12*(322487/625000)^5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by norm_num [contact]) (by norm_num [contact])

public theorem upper_33 : UpperBound 33 76170978 :=
  upper_shift 33 76170978 (2577423/5000000) (2-10*(2577423/5000000)^6) (1+12*(2577423/5000000)^5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by norm_num [contact]) (by norm_num [contact])

public theorem upper_34 : UpperBound 34 147833106 :=
  upper_shift 34 147833106 (5150197/10000000) (2-10*(5150197/10000000)^6) (1+12*(5150197/10000000)^5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by norm_num [contact]) (by norm_num [contact])

public theorem upper_35 : UpperBound 35 287166836 :=
  upper_shift 35 287166836 (5145819/10000000) (2-10*(5145819/10000000)^6) (1+12*(5145819/10000000)^5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by norm_num [contact]) (by norm_num [contact])

end LeapsInBounds.Proofs.WordShift
