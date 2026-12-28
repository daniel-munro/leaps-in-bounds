import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeapsInBounds.Statements.BinaryCode

/-!
# A(28, 12) ≤ 286

Equality in a cubic linear programming bound gives a 56 by 28 matrix.
Using both BW = 0 and B² = 0 in characteristic two, where B = WWᵀ,
rules out one-point intersections. The resulting Gram sums disagree.
For 287 words, parity of the character sums forces the XOR of all
words to complete the code to 288 words, which has just been excluded.

FirstSolve is the name and Lean namespace of my own research project
(Tomimizu Sota, @Sota000-1). I developed the formalization with OpenAI
ChatGPT and Codex. This file adapts that earlier work to the statement
in LeapsInBounds.Statements.BinaryCode.
-/

namespace LeapsInBounds.Proofs.BinaryCode2812Upper286

/-! ## 1. Distance polynomials and their equality conditions -/

namespace FirstSolve

abbrev Word := Fin 28 → Bool

def bitSign (b : Bool) : ℚ :=
  if b then -1 else 1

def pairSign (a b : Bool) : ℚ :=
  if a = b then 1 else -1

theorem bitSign_mul (a b : Bool) :
    bitSign a * bitSign b = pairSign a b := by
  cases a <;> cases b <;>
    norm_num [bitSign, pairSign]

def pairMismatch (a b : Bool) : ℕ :=
  if a = b then 0 else 1

theorem pairSign_linear (a b : Bool) :
    pairSign a b =
      1 - 2 * (pairMismatch a b : ℚ) := by
  cases a <;> cases b <;>
    norm_num [pairSign, pairMismatch]

-- Generic LP argument, independent of the character identification.
theorem lp_bound_abstract {α : Type*} [DecidableEq α]
    (C : Finset α) (f : α → α → ℚ)
    (hd : ∀ x ∈ C, f x x = 288)
    (ho : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → f x y ≤ 0)
    (hl : (C.card : ℚ)^2 ≤ ∑ x ∈ C, ∑ y ∈ C, f x y) :
    C.card ≤ 288 := by
  classical
  have hu : (∑ x ∈ C, ∑ y ∈ C, f x y) ≤ (C.card : ℚ)*288 := by
    calc
      _ ≤ ∑ x ∈ C, ∑ y ∈ C, (if x = y then (288 : ℚ) else 0) := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        by_cases h : x = y
        · subst y
          simp [hd x hx]
        · simpa [h] using ho x hx y hy h
      _ = _ := by
        simp [Finset.sum_ite_eq, *]
  have hn : (0 : ℚ) ≤ C.card := by positivity
  have hb : (C.card : ℚ) ≤ 288 := by nlinarith
  exact_mod_cast hb

theorem lp_lower_abstract {α : Type*} [DecidableEq α]
    (C : Finset α) (a b c : α → α → ℚ)
    (ha : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, a x y)
    (hb : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, b x y)
    (hc : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, c x y) :
    (C.card : ℚ)^2 ≤ ∑ x ∈ C, ∑ y ∈ C,
      (1 + (11/16)*a x y + (1/6)*b x y + (1/16)*c x y) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [pow_two]
  nlinarith

theorem first_moment (x y : Word) :
    (∑ i : Fin 28, pairSign (x i) (y i)) =
      28 - 2 * (∑ i : Fin 28, (pairMismatch (x i) (y i) : ℚ)) := by
  simp only [pairSign_linear, Finset.sum_sub_distrib, ← Finset.mul_sum]
  norm_num

def K1 (d : ℚ) : ℚ :=
  28 - 2*d

def K2 (d : ℚ) : ℚ :=
  ((28 - 2*d)^2 - 28)/2

def K3 (d : ℚ) : ℚ :=
  ((28 - 2*d)^3 - 82*(28 - 2*d))/6

def LPPoly (d : ℚ) : ℚ :=
  1 + (11/16)*K1 d +
      (1/6)*K2 d +
      (1/16)*K3 d

theorem LP_factor (d : ℚ) :
    LPPoly d =
      -((d-12)*(d-16)*(d-18))/12 := by
  unfold LPPoly K1 K2 K3
  ring

theorem LP_zero_value :
    LPPoly 0 = 288 := by
  norm_num [LPPoly, K1, K2, K3]

theorem allowed_distance_cases (d : ℕ)
    (hmin : 12 ≤ d)
    (hmax : d ≤ 28)
    (heven : d % 2 = 0) :
    d = 12 ∨ d = 14 ∨ d = 16 ∨
    d = 18 ∨ d = 20 ∨ d = 22 ∨
    d = 24 ∨ d = 26 ∨ d = 28 := by
  omega

theorem LP_nonpos (d : ℕ)
    (hmin : 12 ≤ d)
    (hmax : d ≤ 28)
    (heven : d % 2 = 0) :
    LPPoly (d : ℚ) ≤ 0 := by
  rcases allowed_distance_cases d hmin hmax heven with
    h | h | h | h | h | h | h | h | h <;>
    subst d <;>
    norm_num [LPPoly, K1, K2, K3]

theorem LP_strict_neg (d : ℕ)
    (hmin : 12 ≤ d)
    (hmax : d ≤ 28)
    (heven : d % 2 = 0)
    (h12 : d ≠ 12)
    (h16 : d ≠ 16)
    (h18 : d ≠ 18) :
    LPPoly (d : ℚ) < 0 := by
  rcases allowed_distance_cases d hmin hmax heven with
    h | h | h | h | h | h | h | h | h <;>
    subst d <;>
    norm_num [LPPoly, K1, K2, K3] at *

-- Ordered distinct coordinate tuples; no enumeration of binary words.
def qsign (x y : Word) (i : Fin 28) : ℚ := pairSign (x i) (y i)

theorem qsign_sq (x y : Word) (i : Fin 28) : qsign x y i * qsign x y i = 1 := by
  unfold qsign pairSign
  split <;> norm_num

def moment (x y : Word) : ℚ := ∑ i, qsign x y i

def tuple2 (x y : Word) : ℚ :=
  ∑ i : Fin 28, ∑ j : Fin 28, if i = j then 0 else qsign x y i * qsign x y j

def tuple3 (x y : Word) : ℚ :=
  ∑ i : Fin 28, ∑ j : Fin 28, ∑ k : Fin 28,
    if i = j ∨ i = k ∨ j = k then 0 else qsign x y i * qsign x y j * qsign x y k

theorem tuple2_point (x y : Word) (i j : Fin 28) :
    (if i = j then 0 else qsign x y i * qsign x y j) =
      qsign x y i * qsign x y j - (if i = j then 1 else 0) := by
  by_cases h : i = j
  · subst j; simp [qsign_sq]
  · simp [h]

theorem tuple2_formula (x y : Word) : tuple2 x y = moment x y ^ 2 - 28 := by
  unfold tuple2 moment
  simp only [tuple2_point, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  norm_num [pow_two]

theorem tuple3_point (x y : Word) (i j k : Fin 28) :
    (if i = j ∨ i = k ∨ j = k then 0 else qsign x y i * qsign x y j * qsign x y k) =
    qsign x y i * qsign x y j * qsign x y k -
      (if i = j then qsign x y k else 0) -
      (if i = k then qsign x y j else 0) -
      (if j = k then qsign x y i else 0) +
      (if i = j ∧ j = k then 2 * qsign x y i else 0) := by
  by_cases a : i = j <;> by_cases b : i = k <;> by_cases c : j = k
  all_goals try subst_vars
  all_goals simp_all [qsign, pairSign]
  all_goals split_ifs <;> norm_num

theorem tuple3_formula (x y : Word) : tuple3 x y = moment x y ^ 3 - 82 * moment x y := by
  classical
  let q : Fin 28 → ℚ := qsign x y
  let m : ℚ := ∑ i, q i
  have h1 : (∑ i : Fin 28, ∑ j : Fin 28, ∑ k : Fin 28, q i * q j * q k) = m^3 := by
    dsimp [m]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have h2 : (∑ i : Fin 28, ∑ j : Fin 28, ∑ k : Fin 28, if i = j then q k else 0) = 28*m := by
    simp [Finset.sum_ite_eq, m, Finset.sum_ite_irrel]
  have h3 : (∑ i : Fin 28, ∑ j : Fin 28, ∑ k : Fin 28, if i = k then q j else 0) = 28*m := by
    simp [Finset.sum_ite_eq, m, nsmul_eq_mul]
  have h4 : (∑ i : Fin 28, ∑ j : Fin 28, ∑ k : Fin 28, if j = k then q i else 0) = 28*m := by
    simp [Finset.sum_ite_eq, m, nsmul_eq_mul, ← Finset.mul_sum]
  have h5 : (∑ i : Fin 28, ∑ j : Fin 28, ∑ k : Fin 28, if i = j ∧ j = k then 2*q i else 0) = 2*m := by
    simp only [ite_and]
    simp [Finset.sum_ite_eq, m, ← Finset.mul_sum, Finset.sum_ite_irrel]
  unfold tuple3
  simp only [tuple3_point, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change _ = m^3 - 82*m
  change (∑ i : Fin 28, ∑ j : Fin 28, ∑ k : Fin 28, q i * q j * q k) - _ - _ - _ + _ = _
  rw [h1, h2, h3, h4, h5]
  ring

-- General positivity for any real-valued (here rational) feature family.
theorem feature_nonneg {ι : Type*} (T : Finset ι) (C : Finset Word)
    (v : ι → Word → ℚ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, ∑ i ∈ T, v i x * v i y := by
  calc
    0 ≤ ∑ i ∈ T, (∑ x ∈ C, v i x)^2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
    _ = _ := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem moment_nonneg (C : Finset Word) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, moment x y := by
  unfold moment qsign
  simp only [← bitSign_mul]
  exact feature_nonneg Finset.univ C (fun i x => bitSign (x i))

-- Algebraic bridge to the polynomial definitions.
theorem K1_moment (x y : Word) :
    K1 (∑ i : Fin 28, (pairMismatch (x i) (y i) : ℚ)) = moment x y := by
  unfold K1 moment qsign
  exact (first_moment x y).symm

theorem K2_tuple (x y : Word) :
    K2 (∑ i : Fin 28, (pairMismatch (x i) (y i) : ℚ)) = tuple2 x y / 2 := by
  rw [tuple2_formula, ← K1_moment]
  unfold K1 K2
  ring

theorem K3_tuple (x y : Word) :
    K3 (∑ i : Fin 28, (pairMismatch (x i) (y i) : ℚ)) = tuple3 x y / 6 := by
  rw [tuple3_formula, ← K1_moment]
  unfold K1 K3
  ring

set_option maxHeartbeats 200000

theorem tuple2_nonneg (C : Finset Word) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, tuple2 x y := by
  have h := feature_nonneg (Finset.univ : Finset (Fin 28 × Fin 28)) C
    (fun p x => if p.1 = p.2 then 0 else bitSign (x p.1) * bitSign (x p.2))
  simp only [Fintype.sum_prod_type] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  unfold tuple2
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases e : i = j <;> simp [e, qsign, ← bitSign_mul]; ring

theorem tuple3_nonneg (C : Finset Word) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, tuple3 x y := by
  have h := feature_nonneg (Finset.univ : Finset (Fin 28 × Fin 28 × Fin 28)) C
    (fun p x => if p.1 = p.2.1 ∨ p.1 = p.2.2 ∨ p.2.1 = p.2.2 then 0 else
      bitSign (x p.1) * bitSign (x p.2.1) * bitSign (x p.2.2))
  simp only [Fintype.sum_prod_type] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  unfold tuple3
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  by_cases e : i = j ∨ i = k ∨ j = k <;> simp [e, qsign, ← bitSign_mul]; ring

def distN (x y : Word) : ℕ := ∑ i, pairMismatch (x i) (y i)

theorem distN_cast (x y : Word) : (distN x y : ℚ) = ∑ i : Fin 28, (pairMismatch (x i) (y i) : ℚ) := by
  unfold distN
  exact Nat.cast_sum _ _

theorem distN_self (x : Word) : distN x x = 0 := by
  simp [distN, pairMismatch]

theorem distN_le (x y : Word) : distN x y ≤ 28 := by
  calc
    _ ≤ ∑ i : Fin 28, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      unfold pairMismatch
      split <;> omega
    _ = _ := by simp

theorem K1_nonneg (C : Finset Word) : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, K1 (distN x y) := by
  simpa only [distN_cast, K1_moment] using moment_nonneg C

theorem K2_nonneg (C : Finset Word) : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, K2 (distN x y) := by
  simp only [distN_cast, K2_tuple]
  have h := tuple2_nonneg C
  calc
    0 ≤ (∑ x ∈ C, ∑ y ∈ C, tuple2 x y) / 2 := div_nonneg h (by norm_num)
    _ = _ := by simp only [Finset.sum_div]

theorem K3_nonneg (C : Finset Word) : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, K3 (distN x y) := by
  simp only [distN_cast, K3_tuple]
  have h := tuple3_nonneg C
  calc
    0 ≤ (∑ x ∈ C, ∑ y ∈ C, tuple3 x y) / 6 := div_nonneg h (by norm_num)
    _ = _ := by simp only [Finset.sum_div]

theorem even_code_bound (C : Finset Word)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) : C.card ≤ 288 := by
  apply lp_bound_abstract C (fun x y => LPPoly (distN x y))
  · intro x hx
    simp only [distN_self, Nat.cast_zero, LP_zero_value]
  · intro x hx y hy hne
    exact LP_nonpos _ (hm x hx y hy hne) (distN_le x y) (he x hx y hy)
  · exact lp_lower_abstract C (fun x y => K1 (distN x y)) (fun x y => K2 (distN x y)) (fun x y => K3 (distN x y)) (K1_nonneg C) (K2_nonneg C) (K3_nonneg C)

theorem equality_moments_generic {α : Type*} (C : Finset α)
    (a b c : α → α → ℚ) (hc : C.card = 288)
    (ha : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, a x y)
    (hb : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, b x y)
    (hd : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, c x y)
    (hu : (∑ x ∈ C, ∑ y ∈ C,
      (1 + (11/16)*a x y + (1/6)*b x y + (1/16)*c x y)) ≤ (288 : ℚ)^2) :
    (∑ x ∈ C, ∑ y ∈ C, a x y) = 0 ∧
    (∑ x ∈ C, ∑ y ∈ C, b x y) = 0 ∧
    (∑ x ∈ C, ∑ y ∈ C, c x y) = 0 := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hc] at hu
  norm_num at hu
  constructor
  · linarith
  constructor <;> linarith

theorem even_code_sum_upper (C : Finset Word)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) :
    (∑ x ∈ C, ∑ y ∈ C, LPPoly (distN x y)) ≤ (C.card : ℚ)*288 := by
  classical
  calc
    _ ≤ ∑ x ∈ C, ∑ y ∈ C, (if x = y then (288 : ℚ) else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      by_cases h : x = y
      · subst y
        simp only [distN_self, Nat.cast_zero, LP_zero_value, ite_true, le_refl]
      · simpa only [ite_eq_right h] using LP_nonpos _ (hm x hx y hy h) (distN_le x y) (he x hx y hy)
    _ = _ := by simp [Finset.sum_ite_eq]

theorem equality_moments_unconditional (C : Finset Word) (hc : C.card = 288)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) :
    (∑ x ∈ C, ∑ y ∈ C, K1 (distN x y)) = 0 ∧
    (∑ x ∈ C, ∑ y ∈ C, K2 (distN x y)) = 0 ∧
    (∑ x ∈ C, ∑ y ∈ C, K3 (distN x y)) = 0 := by
  have h := even_code_sum_upper C hm he
  rw [hc] at h
  have hu : (∑ x ∈ C, ∑ y ∈ C, LPPoly (distN x y)) ≤ (288 : ℚ)^2 := by
    calc
      _ ≤ (288 : ℚ) * 288 := by simpa only [Nat.cast_ofNat] using h
      _ = _ := by norm_num
  exact equality_moments_generic C
    (fun x y => K1 (distN x y))
    (fun x y => K2 (distN x y))
    (fun x y => K3 (distN x y)) hc
    (K1_nonneg C) (K2_nonneg C) (K3_nonneg C) hu

set_option maxHeartbeats 200000

theorem sum_zero_term {α : Type*} (S : Finset α) (f : α → ℚ)
    (hn : ∀ x ∈ S, 0 ≤ f x) (hz : ∑ x ∈ S, f x = 0)
    (x : α) (hx : x ∈ S) : f x = 0 := by
  classical
  have h : f x ≤ ∑ y ∈ S, f y := Finset.single_le_sum (fun y hy => hn y hy) hx
  rw [hz] at h
  exact le_antisymm h (hn x hx)

theorem tight_kernel {α : Type*} [DecidableEq α] (C : Finset α)
    (f : α → α → ℚ) (hc : C.card = 288)
    (hd : ∀ x ∈ C, f x x = 288)
    (ho : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → f x y ≤ 0)
    (hl : (C.card : ℚ)^2 ≤ ∑ x ∈ C, ∑ y ∈ C, f x y)
    (x : α) (hx : x ∈ C) (y : α) (hy : y ∈ C) (hne : x ≠ y) : f x y = 0 := by
  classical
  let g : α → α → ℚ := fun u v => (if u = v then 288 else 0) - f u v
  have hn : ∀ u ∈ C, ∀ v ∈ C, 0 ≤ g u v := by
    intro u hu v hv
    by_cases e : u = v
    · subst v
      simp [g, hd u hu]
    · simpa [g, e] using ho u hu v hv
  have hs : 0 ≤ ∑ u ∈ C, ∑ v ∈ C, g u v := Finset.sum_nonneg (fun u hu => Finset.sum_nonneg (hn u hu))
  have hdiag : (∑ u ∈ C, ∑ v ∈ C, (if u = v then (288 : ℚ) else 0)) = (C.card : ℚ)*288 := by
    simp [Finset.sum_ite_eq]
  have hz : (∑ u ∈ C, ∑ v ∈ C, g u v) = 0 := by
    simp only [g, Finset.sum_sub_distrib, hdiag] at hs ⊢
    rw [hc] at hs hl ⊢
    norm_num at hs hl ⊢
    linarith
  have hr := sum_zero_term C (fun u => ∑ v ∈ C, g u v) (fun u hu => Finset.sum_nonneg (hn u hu)) hz x hx
  have ht := sum_zero_term C (g x) (hn x hx) hr y hy
  simpa [g, hne] using ht

theorem tight_dist_generic {α : Type*} [DecidableEq α] (C : Finset α)
    (d : α → α → ℕ) (hc : C.card = 288)
    (hd : ∀ x ∈ C, d x x = 0)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ d x y)
    (hb : ∀ x ∈ C, ∀ y ∈ C, d x y ≤ 28)
    (he : ∀ x ∈ C, ∀ y ∈ C, d x y % 2 = 0)
    (hl : (C.card : ℚ)^2 ≤ ∑ x ∈ C, ∑ y ∈ C, LPPoly (d x y))
    (x : α) (hx : x ∈ C) (y : α) (hy : y ∈ C) (hne : x ≠ y) :
    d x y = 12 ∨ d x y = 16 ∨ d x y = 18 := by
  have hz := tight_kernel C (fun u v => LPPoly (d u v)) hc
    (fun u hu => by rw [hd u hu]; exact LP_zero_value)
    (fun u hu v hv e => LP_nonpos _ (hm u hu v hv e) (hb u hu v hv) (he u hu v hv)) hl x hx y hy hne
  by_cases h12 : d x y = 12
  · exact Or.inl h12
  by_cases h16 : d x y = 16
  · exact Or.inr (Or.inl h16)
  by_cases h18 : d x y = 18
  · exact Or.inr (Or.inr h18)
  have hn := LP_strict_neg (d x y) (hm x hx y hy hne) (hb x hx y hy) (he x hx y hy) h12 h16 h18
  rw [hz] at hn
  exact (lt_irrefl _ hn).elim

theorem equality_distances (C : Finset Word) (hc : C.card = 288)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0)
    (x : Word) (hx : x ∈ C) (y : Word) (hy : y ∈ C) (hne : x ≠ y) :
    distN x y = 12 ∨ distN x y = 16 ∨ distN x y = 18 := by
  have hl : (C.card : ℚ)^2 ≤ ∑ u ∈ C, ∑ v ∈ C, LPPoly (distN u v) :=
    lp_lower_abstract C (fun u v => K1 (distN u v)) (fun u v => K2 (distN u v)) (fun u v => K3 (distN u v)) (K1_nonneg C) (K2_nonneg C) (K3_nonneg C)
  exact tight_dist_generic C distN hc (fun u _ => distN_self u) hm (fun u _ v _ => distN_le u v) he hl x hx y hy hne

theorem feature_zero_generic {α ι : Type*} (C : Finset α) (T : Finset ι) (v : ι → α → ℚ)
    (hz : ∑ i ∈ T, (∑ x ∈ C, v i x)^2 = 0) (i : ι) (hi : i ∈ T) :
    ∑ x ∈ C, v i x = 0 := by
  have h := sum_zero_term T (fun j => (∑ x ∈ C, v j x)^2) (fun j hj => sq_nonneg _) hz i hi
  rw [pow_two] at h
  exact (mul_eq_zero.mp h).elim id id

theorem local_distribution_arithmetic (a b c : ℚ)
    (h0 : a+b+c=287)
    (h1 : K1 0 + a*K1 12 + b*K1 16 + c*K1 18 = 0)
    (h2 : K2 0 + a*K2 12 + b*K2 16 + c*K2 18 = 0) :
    a=168 ∧ b=63 ∧ c=56 := by
  norm_num [K1, K2] at h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem feature_local_zero {α ι : Type*} (C : Finset α) (T : Finset ι)
    (v : ι → α → ℚ) (hz : ∀ i ∈ T, ∑ x ∈ C, v i x = 0) (y : α) :
    ∑ x ∈ C, ∑ i ∈ T, v i x * v i y = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.sum_mul, hz i hi, zero_mul]

end FirstSolve

/-! ## 2. From arbitrary codes to even codes -/

/-! Parity extension after puncturing the last coordinate.
All distances below use the original FirstSolve definitions. -/
namespace FirstSolve.Astra

def frontCoords : Finset (Fin 28) := Finset.univ.erase 27

def preDist (x y : Word) : ℕ :=
  ∑ i ∈ frontCoords, pairMismatch (x i) (y i)

def zeroWord : Word := fun _ => false

def extend (x : Word) : Word := fun i =>
  if i = 27 then decide (preDist x zeroWord % 2 = 1) else x i

theorem split_dist (x y : Word) :
    distN x y = preDist x y + pairMismatch (x 27) (y 27) := by
  exact (Finset.sum_erase_add Finset.univ (fun i => pairMismatch (x i) (y i))
    (Finset.mem_univ (27 : Fin 28))).symm

theorem parity_sum (s : Finset (Fin 28)) (x y : Word) :
    (∑ i ∈ s, pairMismatch (x i) (y i)) % 2 =
    ((∑ i ∈ s, pairMismatch (x i) false) + ∑ i ∈ s, pairMismatch (y i) false) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h : pairMismatch (x a) (y a) % 2 =
        (pairMismatch (x a) false + pairMismatch (y a) false) % 2 := by
      cases x a <;> cases y a <;> decide
    omega

theorem last_bit (x y : Word) :
    pairMismatch (extend x 27) (extend y 27) = preDist x y % 2 := by
  have h : preDist x y % 2 = (preDist x zeroWord + preDist y zeroWord) % 2 :=
    parity_sum frontCoords x y
  by_cases hx : preDist x zeroWord % 2 = 1 <;>
    by_cases hy : preDist y zeroWord % 2 = 1 <;>
    simp [extend, hx, hy, pairMismatch] <;> omega

theorem extend_dist (x y : Word) :
    distN (extend x) (extend y) = preDist x y + preDist x y % 2 := by
  rw [split_dist, last_bit]
  apply congrArg (· + preDist x y % 2)
  apply Finset.sum_congr rfl
  intro i hi
  have h := (Finset.mem_erase.mp hi).1
  simp only [extend, ite_eq_right h]

theorem extend_zero : extend zeroWord = zeroWord := by
  funext i
  simp [extend, preDist, zeroWord, pairMismatch]

theorem extend_even (x y : Word) : distN (extend x) (extend y) % 2 = 0 := by
  rw [extend_dist]
  omega

theorem extend_even_weight (x : Word) : distN (extend x) zeroWord % 2 = 0 := by
  simpa only [extend_zero] using extend_even x zeroWord

theorem extend_min {x y : Word} (h : 12 ≤ distN x y) :
    12 ≤ distN (extend x) (extend y) := by
  have hb : pairMismatch (x 27) (y 27) ≤ 1 := by
    unfold pairMismatch
    split <;> decide
  rw [split_dist] at h
  rw [extend_dist]
  omega

def Good (C : Finset Word) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y

theorem extend_inj (C : Finset Word) (hm : Good C) :
    Set.InjOn extend (↑C : Set Word) := by
  intro x hx y hy he
  by_contra hxy
  have h := extend_min (hm x hx y hy hxy)
  rw [he, distN_self] at h
  omega

theorem parity_reduction (C : Finset Word) (hm : Good C) :
    ∃ D : Finset Word, D.card = C.card ∧ Good D ∧
      (∀ x ∈ D, ∀ y ∈ D, distN x y % 2 = 0) ∧
      (∀ x ∈ D, distN x zeroWord % 2 = 0) := by
  classical
  refine ⟨C.image extend, Finset.card_image_iff.mpr (extend_inj C hm), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact extend_min (hm a ha b hb (fun e => hxy (congrArg extend e)))
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    exact extend_even a b
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact extend_even_weight a

theorem general_bound_288 (C : Finset Word)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y) : C.card ≤ 288 := by
  obtain ⟨D, hc, hd, he, _⟩ := parity_reduction C hm
  rw [← hc]
  exact even_code_bound D hd he

end FirstSolve.Astra

/-! ## 3. Pair correlations and local moments -/

namespace FirstSolve
set_option maxHeartbeats 400000

def pairFeature (p : Fin 28 × Fin 28) (x : Word) : ℚ :=
  if p.1 = p.2 then 0 else bitSign (x p.1) * bitSign (x p.2)

theorem pairFeature_kernel (x y : Word) :
    (∑ p : Fin 28 × Fin 28, pairFeature p x * pairFeature p y) = tuple2 x y := by
  simp only [Fintype.sum_prod_type]
  unfold tuple2
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases e : i = j <;> simp [pairFeature, e, qsign, ← bitSign_mul]; ring

theorem pairFeature_square_sum (C : Finset Word) :
    (∑ p : Fin 28 × Fin 28, (∑ x ∈ C, pairFeature p x)^2) =
    ∑ x ∈ C, ∑ y ∈ C, tuple2 x y := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [← pairFeature_kernel x y]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem pairFeature_zero (C : Finset Word)
    (hz : ∑ x ∈ C, ∑ y ∈ C, K2 (distN x y) = 0)
    (p : Fin 28 × Fin 28) : ∑ x ∈ C, pairFeature p x = 0 := by
  simp only [distN_cast, K2_tuple, ← Finset.sum_div] at hz
  have ht : ∑ x ∈ C, ∑ y ∈ C, tuple2 x y = 0 := by linarith
  exact feature_zero_generic C Finset.univ pairFeature (by rw [pairFeature_square_sum, ht]) p (Finset.mem_univ p)

theorem local_K2_zero (C : Finset Word)
    (hz : ∑ x ∈ C, ∑ y ∈ C, K2 (distN x y) = 0) (y : Word) :
    ∑ x ∈ C, K2 (distN x y) = 0 := by
  have h := feature_local_zero C Finset.univ pairFeature (fun p _ => pairFeature_zero C hz p) y
  simp only [pairFeature_kernel] at h
  simp only [distN_cast, K2_tuple, ← Finset.sum_div, h, zero_div]

theorem local_K1_zero (C : Finset Word)
    (hz : ∀ i : Fin 28, ∑ x ∈ C, bitSign (x i) = 0) (y : Word) :
    ∑ x ∈ C, K1 (distN x y) = 0 := by
  have h := feature_local_zero C (Finset.univ : Finset (Fin 28)) (fun i x => bitSign (x i)) (fun i _ => hz i) y
  simp only [distN_cast, K1_moment, moment, qsign]
  simpa only [bitSign_mul] using h

end FirstSolve

/-! ## 4. Triple correlations -/

namespace FirstSolve
set_option maxHeartbeats 800000
def tripleFeature (p : Fin 28 × Fin 28 × Fin 28) (x : Word) : ℚ :=
  if p.1 = p.2.1 ∨ p.1 = p.2.2 ∨ p.2.1 = p.2.2 then 0 else bitSign (x p.1) * bitSign (x p.2.1) * bitSign (x p.2.2)

theorem tripleFeature_kernel (x y : Word) :
    (∑ p : Fin 28 × Fin 28 × Fin 28, tripleFeature p x * tripleFeature p y) = tuple3 x y := by
  simp only [Fintype.sum_prod_type]
  unfold tuple3
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  by_cases e : i = j ∨ i = k ∨ j = k <;> simp [tripleFeature, e, qsign, ← bitSign_mul]; ring

theorem tripleFeature_square_sum (C : Finset Word) :
    (∑ p : Fin 28 × Fin 28 × Fin 28, (∑ x ∈ C, tripleFeature p x)^2) =
    ∑ x ∈ C, ∑ y ∈ C, tuple3 x y := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [← tripleFeature_kernel x y]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem tripleFeature_zero (C : Finset Word)
    (hz : ∑ x ∈ C, ∑ y ∈ C, K3 (distN x y) = 0)
    (p : Fin 28 × Fin 28 × Fin 28) : ∑ x ∈ C, tripleFeature p x = 0 := by
  simp only [distN_cast, K3_tuple, ← Finset.sum_div] at hz
  have ht : ∑ x ∈ C, ∑ y ∈ C, tuple3 x y = 0 := by linarith
  exact feature_zero_generic C Finset.univ tripleFeature (by rw [tripleFeature_square_sum, ht]) p (Finset.mem_univ p)

end FirstSolve

/-! ## 5. Vanishing of each linear character -/

namespace FirstSolve
set_option maxHeartbeats 200000

theorem night_moment1 (C : Finset Word) (hz : ∑ x ∈ C, ∑ y ∈ C, K1 (distN x y) = 0) (i : Fin 28) : ∑ x ∈ C, bitSign (x i) = 0 := by
  have h : (∑ j : Fin 28, (∑ x ∈ C, bitSign (x j))^2) = 0 := by
    rw [← hz]
    simp only [distN_cast, K1_moment, moment, qsign]
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_comm (bitSign (y j)) (bitSign (x j))]
    exact bitSign_mul (x j) (y j)
  exact feature_zero_generic C Finset.univ (fun j x => bitSign (x j)) h i (Finset.mem_univ i)

end FirstSolve

/-! ## 6. Distribution of distances from a fixed word -/

namespace FirstSolve
set_option maxHeartbeats 800000

theorem bridge_local_moments (C : Finset Word) (hc : C.card = 288)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) (y : Word) :
    (∑ x ∈ C, K1 (distN x y)) = 0 ∧ (∑ x ∈ C, K2 (distN x y)) = 0 := by
  obtain ⟨h1,h2,h3⟩ := equality_moments_unconditional C hc hm he
  exact ⟨local_K1_zero C (night_moment1 C h1) y, local_K2_zero C h2 y⟩

theorem bridge_distribution_generic {α : Type*} [DecidableEq α] (C : Finset α) (y : α) (d : α → ℕ)
    (hy : y ∈ C) (hc : C.card = 288) (hd : d y = 0)
    (hr : ∀ x ∈ C, x ≠ y → d x = 12 ∨ d x = 16 ∨ d x = 18)
    (h1 : ∑ x ∈ C, K1 (d x) = 0) (h2 : ∑ x ∈ C, K2 (d x) = 0) :
    (C.filter (fun x => d x = 12)).card = 168 ∧
    (C.filter (fun x => d x = 16)).card = 63 ∧
    (C.filter (fun x => d x = 18)).card = 56 := by
  classical
  let a := (C.filter (fun x => d x = 12)).card
  let b := (C.filter (fun x => d x = 16)).card
  let c := (C.filter (fun x => d x = 18)).card
  have hs (f : ℕ → ℚ) : (∑ x ∈ C, f (d x)) = f 0 + (a : ℚ)*f 12 + (b : ℚ)*f 16 + (c : ℚ)*f 18 := by
    calc
      _ = ∑ x ∈ C, ((if x = y then f 0 else 0) + (if d x = 12 then f 12 else 0) + (if d x = 16 then f 16 else 0) + (if d x = 18 then f 18 else 0)) := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases e : x = y
        · subst x; simp [hd]
        · rcases hr x hx e with h|h|h <;> simp [e,h]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_filter]
        have hsingle : C.filter (fun x => x = y) = {y} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · intro h
            subst x
            exact ⟨hy, rfl⟩
        rw [hsingle]
        simp [a,b,c,nsmul_eq_mul]
  have h0 := hs (fun _ => 1)
  simp [hc] at h0
  have ha := hs (fun n => K1 n)
  have hb := hs (fun n => K2 n)
  rw [h1] at ha
  rw [h2] at hb
  obtain ⟨ha',hb',hc'⟩ := local_distribution_arithmetic (a : ℚ) (b : ℚ) (c : ℚ) (by linarith) ha.symm hb.symm
  exact ⟨by exact_mod_cast ha', by exact_mod_cast hb', by exact_mod_cast hc'⟩

theorem bridge_distribution (C : Finset Word) (hc : C.card = 288)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) (y : Word) (hy : y ∈ C) :
    (C.filter (fun x => distN x y = 12)).card = 168 ∧
    (C.filter (fun x => distN x y = 16)).card = 63 ∧
    (C.filter (fun x => distN x y = 18)).card = 56 := by
  obtain ⟨h1,h2⟩ := bridge_local_moments C hc hm he y
  exact bridge_distribution_generic C y (fun x => distN x y) hy hc (distN_self y) (fun x hx hne => equality_distances C hc hm he x hx y hy hne) h1 h2
end FirstSolve

/-! ## 7. Binary rows, intersections, and complementation -/

namespace FirstSolve
set_option maxHeartbeats 800000

def zeroWord : Word := fun _ => false
def complementWord (x : Word) : Word := fun i => !(x i)
def rowWeight (x : Word) : ℕ := ∑ i : Fin 28, pairMismatch (x i) false
def rowOverlap (x y : Word) : ℕ := ∑ i : Fin 28, (if x i = true ∧ y i = true then 1 else 0)
theorem row_zero_dist (x : Word) : distN x zeroWord = rowWeight x := by rfl

theorem row_complement_weight (x : Word) : rowWeight x + rowWeight (complementWord x) = 28 := by
  unfold rowWeight
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i : Fin 28, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      cases h : x i <;> simp [complementWord, pairMismatch, h]
    _ = 28 := by simp

theorem row_complement_injective : Function.Injective complementWord := by
  intro x y h
  funext i
  have hi := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp_all [complementWord]

theorem row_complement_dist (x y : Word) : distN (complementWord x) (complementWord y) = distN x y := by
  unfold distN
  apply Finset.sum_congr rfl
  intro i hi
  cases hx : x i <;> cases hy : y i <;> simp [complementWord, pairMismatch, hx, hy]

theorem row_overlap_identity (x y : Word) : distN x y + 2 * rowOverlap x y = rowWeight x + rowWeight y := by
  unfold distN rowOverlap rowWeight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases hx : x i <;> cases hy : y i <;> simp [pairMismatch]

theorem row_shell_card (C : Finset Word) (hc : C.card = 288)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) (hz : zeroWord ∈ C) :
    (C.filter (fun x => rowWeight x = 18)).card = 56 := by
  exact (bridge_distribution C hc hm he zeroWord hz).2.2

theorem row_shell_weight (x : Word) (h : rowWeight x = 18) : rowWeight (complementWord x) = 10 := by
  have := row_complement_weight x
  omega

theorem row_shell_overlap (x y : Word) (hx : rowWeight x = 18) (hy : rowWeight y = 18)
    (hd : distN x y = 12 ∨ distN x y = 16 ∨ distN x y = 18) :
    rowOverlap (complementWord x) (complementWord y) = 1 ∨ rowOverlap (complementWord x) (complementWord y) = 2 ∨ rowOverlap (complementWord x) (complementWord y) = 4 := by
  have h := row_overlap_identity (complementWord x) (complementWord y)
  rw [row_complement_dist, row_shell_weight x hx, row_shell_weight y hy] at h
  omega

end FirstSolve

/-! ## 8. Converting sign sums to frequencies -/

namespace FirstSolve
set_option maxHeartbeats 800000

theorem design_single (C : Finset Word) (hc : C.card = 288)
    (hz : ∀ i : Fin 28, ∑ x ∈ C, bitSign (x i) = 0) (i : Fin 28) :
    (C.filter (fun x => x i = true)).card = 144 := by
  classical
  have hp (x : Word) : bitSign (x i) = 1 - 2 * (if x i = true then (1 : ℚ) else 0) := by
    cases h : x i <;> norm_num [bitSign, h]
  have h := hz i
  simp only [hp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at h
  simp [hc, nsmul_eq_mul] at h
  have hh : ((C.filter (fun x => x i = true)).card : ℚ) = 144 := by linarith
  exact_mod_cast hh

theorem design_pair_sign (C : Finset Word)
    (hz : ∑ x ∈ C, ∑ y ∈ C, K2 (distN x y) = 0)
    (i j : Fin 28) (hne : i ≠ j) :
    ∑ x ∈ C, bitSign (x i) * bitSign (x j) = 0 := by
  simpa [pairFeature, hne] using pairFeature_zero C hz (i,j)

theorem design_triple_sign (C : Finset Word)
    (hz : ∑ x ∈ C, ∑ y ∈ C, K3 (distN x y) = 0)
    (i j k : Fin 28) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ x ∈ C, bitSign (x i) * bitSign (x j) * bitSign (x k) = 0 := by
  simpa [tripleFeature, hij, hik, hjk] using tripleFeature_zero C hz (i,j,k)

theorem design_pair_indicator (a b : Bool) :
    (if a = true ∧ b = true then (4 : ℚ) else 0) =
    1 - bitSign a - bitSign b + bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

theorem design_triple_indicator (a b c : Bool) :
    (if a = true ∧ b = true ∧ c = true then (8 : ℚ) else 0) =
    1 - bitSign a - bitSign b - bitSign c + bitSign a * bitSign b +
    bitSign a * bitSign c + bitSign b * bitSign c - bitSign a * bitSign b * bitSign c := by
  cases a <;> cases b <;> cases c <;> norm_num [bitSign]
end FirstSolve

/-! ## 9. Uniformity on at most three coordinates -/

namespace FirstSolve
set_option maxHeartbeats 800000

theorem oa_pair (C : Finset Word) (hc : C.card = 288)
    (hs : ∀ i : Fin 28, ∑ x ∈ C, bitSign (x i) = 0)
    (hp : ∀ i j : Fin 28, i ≠ j → ∑ x ∈ C, bitSign (x i) * bitSign (x j) = 0)
    (i j : Fin 28) (hne : i ≠ j) :
    (C.filter (fun x => x i = true ∧ x j = true)).card = 72 := by
  classical
  have h : (∑ x ∈ C, (if x i = true ∧ x j = true then (4 : ℚ) else 0)) =
      ∑ x ∈ C, (1 - bitSign (x i) - bitSign (x j) + bitSign (x i) * bitSign (x j)) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact design_pair_indicator (x i) (x j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter] at h
  simp [hc, hs i, hs j, hp i j hne, nsmul_eq_mul] at h
  have hh : ((C.filter (fun x => x i = true ∧ x j = true)).card : ℚ) = 72 := by linarith
  exact_mod_cast hh

theorem oa_triple (C : Finset Word) (hc : C.card = 288)
    (hs : ∀ i : Fin 28, ∑ x ∈ C, bitSign (x i) = 0)
    (hp : ∀ i j : Fin 28, i ≠ j → ∑ x ∈ C, bitSign (x i) * bitSign (x j) = 0)
    (ht : ∀ i j k : Fin 28, i ≠ j → i ≠ k → j ≠ k → ∑ x ∈ C, bitSign (x i) * bitSign (x j) * bitSign (x k) = 0)
    (i j k : Fin 28) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (C.filter (fun x => x i = true ∧ x j = true ∧ x k = true)).card = 36 := by
  classical
  have h : (∑ x ∈ C, (if x i = true ∧ x j = true ∧ x k = true then (8 : ℚ) else 0)) =
      ∑ x ∈ C, (1 - bitSign (x i) - bitSign (x j) - bitSign (x k) + bitSign (x i) * bitSign (x j) + bitSign (x i) * bitSign (x k) + bitSign (x j) * bitSign (x k) - bitSign (x i) * bitSign (x j) * bitSign (x k)) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact design_triple_indicator (x i) (x j) (x k)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter] at h
  simp [hc, hs i, hs j, hs k, hp i j hij, hp i k hik, hp j k hjk, ht i j k hij hik hjk, nsmul_eq_mul] at h
  have hh : ((C.filter (fun x => x i = true ∧ x j = true ∧ x k = true)).card : ℚ) = 36 := by linarith
  exact_mod_cast hh

theorem oa_signs (C : Finset Word) (hc : C.card = 288)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) :
    (∀ i : Fin 28, ∑ x ∈ C, bitSign (x i) = 0) ∧
    (∀ i j : Fin 28, i ≠ j → ∑ x ∈ C, bitSign (x i) * bitSign (x j) = 0) ∧
    (∀ i j k : Fin 28, i ≠ j → i ≠ k → j ≠ k → ∑ x ∈ C, bitSign (x i) * bitSign (x j) * bitSign (x k) = 0) := by
  obtain ⟨h1,h2,h3⟩ := equality_moments_unconditional C hc hm he
  exact ⟨night_moment1 C h1, design_pair_sign C h2, design_triple_sign C h3⟩

end FirstSolve

/-! ## 10. Numerical consequences of the slice moments -/

namespace FirstSolve
set_option maxHeartbeats 800000

theorem column_single_counts (a b c : ℕ) (h0 : a+b+c=144) (h1 : 12*a+16*b+18*c=2088) (h2 : 144*a+256*b+324*c=31248) : a=72 ∧ b=36 ∧ c=36 := by omega

theorem column_pair_parity (a b c : ℕ) (h0 : a+b+c=72) (h1 : 12*a+16*b+18*c=1080) : c%2=0 := by omega

end FirstSolve

/-! ## 11. Slice identities by double counting -/

/-! First and second weight moments on one- and two-coordinate slices.
The second moment is obtained by applying the first moments once more. -/
namespace FirstSolve

theorem slice_sum (S : Finset Word) (f : Word → ℕ) :
    (∑ x ∈ S, rowWeight x * f x) =
      ∑ i : Fin 28, ∑ x ∈ S.filter (fun x => x i = true), f x := by
  unfold rowWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases x i <;> simp [pairMismatch]

theorem slice_count (S : Finset Word) :
    (∑ x ∈ S, rowWeight x) = ∑ i : Fin 28, (S.filter (fun x => x i = true)).card := by
  simpa using slice_sum S (fun _ => 1)

variable (C : Finset Word) (hc : C.card = 288)
    (hs : ∀ i : Fin 28, ∑ x ∈ C, bitSign (x i) = 0)
    (hp : ∀ i j : Fin 28, i ≠ j → ∑ x ∈ C, bitSign (x i) * bitSign (x j) = 0)
    (ht : ∀ i j k : Fin 28, i ≠ j → i ≠ k → j ≠ k →
      ∑ x ∈ C, bitSign (x i) * bitSign (x j) * bitSign (x k) = 0)

include hc hs hp in
theorem column_single_first (i : Fin 28) :
    (∑ x ∈ C.filter (fun x => x i = true), rowWeight x) = 2088 := by
  rw [slice_count]
  calc
    _ = ∑ j : Fin 28, (72 + if j = i then 72 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.filter_filter]
      by_cases h : j = i
      · subst j
        simpa using design_single C hc hs i
      · simpa [h] using oa_pair C hc hs hp i j (Ne.symm h)
    _ = 2088 := by simp [Finset.sum_add_distrib]

include hc hs hp ht in
theorem column_pair_first (i j : Fin 28) (hij : i ≠ j) :
    (∑ x ∈ C.filter (fun x => x i = true ∧ x j = true), rowWeight x) = 1080 := by
  rw [slice_count]
  calc
    _ = ∑ k : Fin 28, (36 + (if k = i then 36 else 0) +
        (if k = j then 36 else 0) : ℕ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.filter_filter]
      by_cases hi : k = i
      · subst k
        simpa [hij, and_assoc, and_left_comm, and_comm] using oa_pair C hc hs hp i j hij
      by_cases hj : k = j
      · subst k
        simpa [hi, and_assoc] using oa_pair C hc hs hp i j hij
      simpa [hi, hj, and_assoc] using oa_triple C hc hs hp ht i j k hij (Ne.symm hi) (Ne.symm hj)
    _ = 1080 := by simp [Finset.sum_add_distrib]

include hc hs hp ht in
theorem column_single_second (i : Fin 28) :
    (∑ x ∈ C.filter (fun x => x i = true), rowWeight x ^ 2) = 31248 := by
  simp only [pow_two]
  rw [slice_sum _ rowWeight]
  calc
    _ = ∑ j : Fin 28, (1080 + if j = i then 1008 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.filter_filter]
      by_cases h : j = i
      · subst j
        simpa using column_single_first C hc hs hp i
      · simpa [h] using column_pair_first C hc hs hp ht i j (Ne.symm h)
    _ = 31248 := by simp [Finset.sum_add_distrib]

end FirstSolve

/-! ## 12. Splitting a slice by weight -/

namespace FirstSolve
set_option maxHeartbeats 1000000

theorem slice_moments_partition (S : Finset Word)
    (h : ∀ x ∈ S, rowWeight x = 12 ∨ rowWeight x = 16 ∨ rowWeight x = 18) :
    let a := (S.filter (fun x => rowWeight x = 12)).card
    let b := (S.filter (fun x => rowWeight x = 16)).card
    let c := (S.filter (fun x => rowWeight x = 18)).card
    S.card = a+b+c ∧ (∑ x ∈ S, rowWeight x) = 12*a+16*b+18*c ∧
      (∑ x ∈ S, rowWeight x ^ 2) = 144*a+256*b+324*c := by
  classical
  let A := S.filter (fun x => rowWeight x = 12)
  let B := S.filter (fun x => rowWeight x = 16)
  let D := S.filter (fun x => rowWeight x = 18)
  have hab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    omega
  have hd : Disjoint (A ∪ B) D := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h2 := (Finset.mem_filter.mp hy).2
    rcases Finset.mem_union.mp hx with hx | hx
    · have h1 := (Finset.mem_filter.mp hx).2
      omega
    · have h1 := (Finset.mem_filter.mp hx).2
      omega
  have hu : A ∪ B ∪ D = S := by
    ext x
    simp only [A, B, D, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((hx | hx) | hx) <;> exact hx.1
    · intro hx
      rcases h x hx with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨hx,h1⟩)
      · exact Or.inl (Or.inr ⟨hx,h1⟩)
      · exact Or.inr ⟨hx,h1⟩
  have hm (k : ℕ) (f : ℕ → ℕ) :
      (∑ x ∈ S.filter (fun x => rowWeight x = k), f (rowWeight x)) =
      f k * (S.filter (fun x => rowWeight x = k)).card := by
    calc
      _ = ∑ _x ∈ S.filter (fun x => rowWeight x = k), f k := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ = _ := by simp [Nat.mul_comm]
  change S.card = A.card+B.card+D.card ∧ _
  constructor
  · calc
      S.card = (A ∪ B ∪ D).card := congrArg Finset.card hu.symm
      _ = _ := by rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hab]
  · constructor
    · calc
        _ = (∑ x ∈ A, rowWeight x) + (∑ x ∈ B, rowWeight x) + ∑ x ∈ D, rowWeight x := by
          rw [← Finset.sum_union hab, ← Finset.sum_union hd, hu]
        _ = _ := by simpa [A,B,D] using congrArg₂ (· + ·) (congrArg₂ (· + ·) (hm 12 id) (hm 16 id)) (hm 18 id)
    · calc
        _ = (∑ x ∈ A, rowWeight x ^ 2) + (∑ x ∈ B, rowWeight x ^ 2) + ∑ x ∈ D, rowWeight x ^ 2 := by
          rw [← Finset.sum_union hab, ← Finset.sum_union hd, hu]
        _ = _ := by
          rw [show (144 : ℕ) = 12^2 by decide, show (256 : ℕ) = 16^2 by decide,
            show (324 : ℕ) = 18^2 by decide]
          exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
            (hm 12 (fun n => n^2)) (hm 16 (fun n => n^2))) (hm 18 (fun n => n^2))

end FirstSolve

/-! ## 13. Column counts in the weight-18 shell -/

namespace FirstSolve
set_option maxHeartbeats 1000000

theorem shell_single_count (C : Finset Word) (hc : C.card = 288)
    (hs : ∀ i : Fin 28, ∑ x ∈ C, bitSign (x i) = 0)
    (hp : ∀ i j : Fin 28, i ≠ j → ∑ x ∈ C, bitSign (x i) * bitSign (x j) = 0)
    (ht : ∀ i j k : Fin 28, i ≠ j → i ≠ k → j ≠ k → ∑ x ∈ C, bitSign (x i) * bitSign (x j) * bitSign (x k) = 0)
    (i : Fin 28)
    (hr : ∀ x ∈ C, x i = true → rowWeight x = 12 ∨ rowWeight x = 16 ∨ rowWeight x = 18) :
    ((C.filter (fun x => x i = true)).filter (fun x => rowWeight x = 18)).card = 36 := by
  classical
  obtain ⟨h0,h1,h2⟩ := slice_moments_partition (C.filter (fun x => x i = true)) (fun x hx => hr x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  rw [design_single C hc hs i] at h0
  rw [column_single_first C hc hs hp i] at h1
  rw [column_single_second C hc hs hp ht i] at h2
  exact (column_single_counts _ _ _ h0.symm h1.symm h2.symm).2.2

theorem shell_pair_count_even (C : Finset Word) (hc : C.card = 288)
    (hs : ∀ i : Fin 28, ∑ x ∈ C, bitSign (x i) = 0)
    (hp : ∀ i j : Fin 28, i ≠ j → ∑ x ∈ C, bitSign (x i) * bitSign (x j) = 0)
    (ht : ∀ i j k : Fin 28, i ≠ j → i ≠ k → j ≠ k → ∑ x ∈ C, bitSign (x i) * bitSign (x j) * bitSign (x k) = 0)
    (i j : Fin 28) (hij : i ≠ j)
    (hr : ∀ x ∈ C, x i = true → rowWeight x = 12 ∨ rowWeight x = 16 ∨ rowWeight x = 18) :
    ((C.filter (fun x => x i = true ∧ x j = true)).filter (fun x => rowWeight x = 18)).card % 2 = 0 := by
  classical
  obtain ⟨h0,h1,_⟩ := slice_moments_partition (C.filter (fun x => x i = true ∧ x j = true)) (fun x hx => hr x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2.1)
  rw [oa_pair C hc hs hp i j hij] at h0
  rw [column_pair_first C hc hs hp ht i j hij] at h1
  exact column_pair_parity _ _ _ h0.symm h1.symm

end FirstSolve

/-! ## 14. Counts for the translated code -/

namespace FirstSolve
set_option maxHeartbeats 1000000

def shell (C : Finset Word) := C.filter (fun x => rowWeight x = 18)

theorem shell_counts_from_code (C : Finset Word) (hc : C.card = 288)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) (hz : zeroWord ∈ C) :
    (∀ i : Fin 28, ((shell C).filter (fun x => x i = true)).card = 36) ∧
    (∀ i j : Fin 28, i ≠ j → ((shell C).filter (fun x => x i = true ∧ x j = true)).card % 2 = 0) := by
  classical
  obtain ⟨hs,hp,ht⟩ := oa_signs C hc hm he
  have hr (i : Fin 28) (x : Word) (hx : x ∈ C) (hi : x i = true) :
      rowWeight x = 12 ∨ rowWeight x = 16 ∨ rowWeight x = 18 := by
    have hn : x ≠ zeroWord := by
      intro h
      subst x
      simp [zeroWord] at hi
    simpa only [row_zero_dist] using equality_distances C hc hm he x hx zeroWord hz hn
  constructor
  · intro i
    simpa [shell, Finset.filter_filter, and_comm] using shell_single_count C hc hs hp ht i (hr i)
  · intro i j hij
    simpa [shell, Finset.filter_filter, and_comm] using shell_pair_count_even C hc hs hp ht i j hij (hr i)

theorem shell_false_count (C : Finset Word) (hc : (shell C).card = 56)
    (i : Fin 28) (hi : ((shell C).filter (fun x => x i = true)).card = 36) :
    ((shell C).filter (fun x => x i = false)).card = 20 := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := shell C) (p := fun x => x i = true)
  have he : (shell C).filter (fun x => ¬ x i = true) = (shell C).filter (fun x => x i = false) := by
    ext x
    cases hx : x i <;> simp [hx]
  rw [he, hi, hc] at h
  omega

end FirstSolve

/-! ## 15. Parity survives complementation -/

namespace FirstSolve
set_option maxHeartbeats 1000000

theorem shell_false_pair_even (C : Finset Word) (hc : (shell C).card = 56)
    (i j : Fin 28)
    (hi : ((shell C).filter (fun x => x i = true)).card = 36)
    (hj : ((shell C).filter (fun x => x j = true)).card = 36)
    (hp : ((shell C).filter (fun x => x i = true ∧ x j = true)).card % 2 = 0) :
    ((shell C).filter (fun x => x i = false ∧ x j = false)).card % 2 = 0 := by
  classical
  let A := (shell C).filter (fun x => x i = true)
  let B := (shell C).filter (fun x => x j = true)
  have hab : A ∩ B = (shell C).filter (fun x => x i = true ∧ x j = true) := by
    ext x
    simp [A, B, and_assoc, and_left_comm, and_comm]
  have hd : shell C \ (A ∪ B) = (shell C).filter (fun x => x i = false ∧ x j = false) := by
    ext x
    cases h1 : x i <;> cases h2 : x j <;> simp [A, B, h1, h2]
  have hsub : A ∪ B ⊆ shell C := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).1
    · exact (Finset.mem_filter.mp hx).1
  have hu := Finset.card_union_add_card_inter A B
  have hs := Finset.card_sdiff_of_subset hsub
  change A.card = 36 at hi
  change B.card = 36 at hj
  rw [hab, hi, hj] at hu
  rw [hd, hc] at hs
  omega

end FirstSolve

/-! ## 16. Translation to the origin -/

namespace FirstSolve

def translateWord (z x : Word) : Word := fun i => if z i then !(x i) else x i

theorem translate_self (z : Word) : translateWord z z = zeroWord := by
  funext i
  cases h : z i <;> simp [translateWord, zeroWord, h]

theorem translate_injective (z : Word) : Function.Injective (translateWord z) := by
  intro x y h
  funext i
  have hi := congrFun h i
  cases hz : z i <;> cases hx : x i <;> cases hy : y i <;> simp_all [translateWord]

theorem translate_dist (z x y : Word) : distN (translateWord z x) (translateWord z y) = distN x y := by
  unfold distN
  apply Finset.sum_congr rfl
  intro i hi
  cases hz : z i <;> cases hx : x i <;> cases hy : y i <;> simp [translateWord, pairMismatch, hz, hx, hy]

theorem translate_code (C : Finset Word) (hc : C.card = 288)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) :
    ∃ D : Finset Word, D.card = 288 ∧ zeroWord ∈ D ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → 12 ≤ distN x y) ∧
      (∀ x ∈ D, ∀ y ∈ D, distN x y % 2 = 0) := by
  classical
  have hn : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := hn
  refine ⟨C.image (translateWord z), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (translate_injective z), hc]
  · exact Finset.mem_image.mpr ⟨z,hz,translate_self z⟩
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [translate_dist]
    exact hm a ha b hb (fun h => hxy (congrArg (translateWord z) h))
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [translate_dist]
    exact he a ha b hb

end FirstSolve

/-! ## 17. The 56 by 28 incidence matrix -/

namespace FirstSolve
set_option maxHeartbeats 1000000

-- Rows are indexed by distinct shell words, rather than an arbitrary enumeration.
def MatrixConditions (S : Finset Word) : Prop :=
  S.card = 56 ∧
  (∀ x ∈ S, rowWeight x = 10) ∧
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → rowOverlap x y = 1 ∨ rowOverlap x y = 2 ∨ rowOverlap x y = 4) ∧
  (∀ i : Fin 28, (S.filter (fun x => x i = true)).card = 20) ∧
  (∀ i j : Fin 28, i ≠ j → (S.filter (fun x => x i = true ∧ x j = true)).card % 2 = 0)

theorem complement_filter_card (S : Finset Word) (p q : Word → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x, p (complementWord x) ↔ q x) :
    ((S.image complementWord).filter p).card = (S.filter q).card := by
  classical
  have he : (S.image complementWord).filter p = (S.filter q).image complementWord := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hp⟩
      exact ⟨x,⟨hx,(h x).mp hp⟩,rfl⟩
    · rintro ⟨x,⟨hx,hq⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(h x).mpr hq⟩
  rw [he, Finset.card_image_of_injective _ row_complement_injective]

theorem matrix_from_even_code (C : Finset Word) (hc : C.card = 288)
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) :
    ∃ S : Finset Word, MatrixConditions S := by
  classical
  obtain ⟨D,hd,hz,hmD,heD⟩ := translate_code C hc hm he
  have hcard : (shell D).card = 56 := row_shell_card D hd hmD heD hz
  obtain ⟨hs,hp⟩ := shell_counts_from_code D hd hmD heD hz
  refine ⟨(shell D).image complementWord, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ row_complement_injective, hcard]
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact row_shell_weight a (Finset.mem_filter.mp ha).2
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := fun e => hxy (congrArg complementWord e)
    exact row_shell_overlap a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (equality_distances D hd hmD heD a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)
  · intro i
    rw [complement_filter_card (shell D) (fun x => x i = true) (fun x => x i = false) (by intro x; cases h : x i <;> simp [complementWord,h])]
    exact shell_false_count D hcard i (hs i)
  · intro i j hij
    rw [complement_filter_card (shell D) (fun x => x i = true ∧ x j = true) (fun x => x i = false ∧ x j = false) (by intro x; cases h : x i <;> cases k : x j <;> simp [complementWord,h,k])]
    exact shell_false_pair_even D hcard i j (hs i) (hs j) (hp i j hij)

end FirstSolve

/-! ## 18. Reduction of the extremal bound to a matrix obstruction -/

namespace FirstSolve.Astra

theorem matrix_from_general_code (C : Finset Word) (hc : C.card = 288) (hm : Good C) :
    ∃ S : Finset Word, MatrixConditions S := by
  obtain ⟨D, hd, hmin, he, _⟩ := parity_reduction C hm
  exact matrix_from_even_code D (hd.trans hc) hmin he

theorem bound_of_matrix_exclusion
    (exclude : ∀ S : Finset Word, MatrixConditions S → False)
    (C : Finset Word) (hm : Good C) : C.card ≤ 287 := by
  have hu := general_bound_288 C hm
  by_contra h
  obtain ⟨S, hS⟩ := matrix_from_general_code C (by omega) hm
  exact exclude S hS

end FirstSolve.Astra

/-! ## 19. Eliminating one-point intersections -/

/-!
Two uses of even column intersections remove all intersections of size one.
Over F₂, writing A = W Wᵀ, the relevant identities are A W = 0 and A² = 0.
We work with natural numbers and divisibility throughout.
-/
namespace FirstSolve.Astra
set_option maxHeartbeats 800000

def entry (x : Word) (i : Fin 28) : ℕ := pairMismatch (x i) false

theorem entry_sum (x : Word) : ∑ i, entry x i = rowWeight x := rfl

theorem entry_mul (x y : Word) (i : Fin 28) :
    entry x i * entry y i = if x i = true ∧ y i = true then 1 else 0 := by
  cases hx : x i <;> cases hy : y i <;> simp [entry, pairMismatch, hx, hy]

theorem inner_row (x y : Word) :
    ∑ i, entry x i * entry y i = rowOverlap x y :=
  Finset.sum_congr rfl (fun i _ => entry_mul x y i)

theorem overlap_symm (x y : Word) : rowOverlap x y = rowOverlap y x := by
  rw [← inner_row, ← inner_row y x]
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _

theorem overlap_self (x : Word) : rowOverlap x x = rowWeight x := by
  unfold rowOverlap rowWeight
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> simp [pairMismatch]

def colGram (S : Finset Word) (i j : Fin 28) : ℕ :=
  ∑ x ∈ S, entry x i * entry x j

theorem colGram_card (S : Finset Word) (i j : Fin 28) :
    colGram S i j = (S.filter (fun x => x i = true ∧ x j = true)).card := by
  unfold colGram
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases hi : x i <;> cases hj : x j <;> simp [entry, pairMismatch, hi, hj]

theorem colGram_diag (S : Finset Word) (h : MatrixConditions S) (i : Fin 28) :
    colGram S i i = 20 := by
  rw [colGram_card]
  simpa using h.2.2.2.1 i

theorem colGram_even (S : Finset Word) (h : MatrixConditions S) (i j : Fin 28) :
    2 ∣ colGram S i j := by
  by_cases e : i = j
  · subst j
    rw [colGram_diag S h]
    decide
  · rw [colGram_card]
    exact Nat.dvd_of_mod_eq_zero (h.2.2.2.2 i j e)

/-- The same triple product, associated in two ways. -/
theorem mixed_gram (S : Finset Word) (x : Word) (i : Fin 28) :
    (∑ y ∈ S, rowOverlap x y * entry y i) =
      ∑ j, entry x j * colGram S j i := by
  simp only [← inner_row, colGram, Finset.sum_mul, Finset.mul_sum, Nat.mul_assoc]
  rw [Finset.sum_comm]

theorem mixed_even (S : Finset Word) (h : MatrixConditions S) (x : Word) (i : Fin 28) :
    2 ∣ ∑ y ∈ S, rowOverlap x y * entry y i := by
  rw [mixed_gram]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (colGram_even S h j i) _

theorem square_even (S : Finset Word) (h : MatrixConditions S) (x z : Word) :
    2 ∣ ∑ y ∈ S, rowOverlap x y * rowOverlap z y := by
  have he : (∑ y ∈ S, rowOverlap x y * rowOverlap z y) =
      ∑ i, entry z i * ∑ y ∈ S, rowOverlap x y * entry y i := by
    simp only [← inner_row z, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun _ _ => Nat.mul_left_comm _ _ _
  rw [he]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (mixed_even S h x i) _

/-- An odd summand in an even sum cannot be the only one. -/
theorem another_odd {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (a : α) (ha : a ∈ S) (hs : 2 ∣ ∑ b ∈ S, f b) (ho : ¬ 2 ∣ f a) :
    ∃ b ∈ S, b ≠ a ∧ ¬ 2 ∣ f b := by
  by_contra hn
  have he : 2 ∣ ∑ b ∈ S.erase a, f b := by
    apply Finset.dvd_sum
    intro b hb
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hb
    by_contra hodd
    exact hn ⟨b, hmem, hne, hodd⟩
  have eq := Finset.sum_erase_add S f ha
  omega

theorem odd_overlap (S : Finset Word) (h : MatrixConditions S)
    {x y : Word} (hx : x ∈ S) (hy : y ∈ S) (ho : ¬ 2 ∣ rowOverlap x y) :
    rowOverlap x y = 1 := by
  by_cases e : x = y
  · subst y
    rw [overlap_self, h.2.1 x hx] at ho
    omega
  · rcases h.2.2.1 x hx y hy e with hh | hh | hh <;> omega

theorem overlap_le (S : Finset Word) (h : MatrixConditions S)
    {x y : Word} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : rowOverlap x y ≤ 4 := by
  rcases h.2.2.1 x hx y hy hne with hh | hh | hh <;> omega

/-- A triple-covered coordinate makes the first two terms of inclusion-exclusion
strict. At each coordinate of multiplicity t we use t ≤ 1 + t.choose 2. -/
theorem four_rows (x y z w : Word) (i : Fin 28)
    (hx : x i = true) (hy : y i = true) (hz : z i = true) :
    rowWeight x + rowWeight y + rowWeight z + rowWeight w <
      28 + rowOverlap x y + rowOverlap x z + rowOverlap x w +
        rowOverlap y z + rowOverlap y w + rowOverlap z w := by
  have hb :
      (∑ j, (entry x j + entry y j + entry z j + entry w j)) <
      ∑ j, (1 + entry x j * entry y j + entry x j * entry z j +
        entry x j * entry w j + entry y j * entry z j + entry y j * entry w j +
        entry z j * entry w j) := by
    apply Finset.sum_lt_sum
    · intro j _
      cases a : x j <;> cases b : y j <;> cases c : z j <;> cases d : w j <;>
        simp [entry, pairMismatch, a, b, c, d]
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      cases a : w i <;> simp [entry, pairMismatch, hx, hy, hz, a]
  simpa only [Finset.sum_add_distrib, entry_sum, inner_row, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using hb

/-- A contact at i would force a second contact there by AW = 0.
The two neighbors would then have a second common neighbor by A² = 0.
But their four supports cannot fit into 28 coordinates. -/
theorem no_contact (S : Finset Word) (h : MatrixConditions S)
    (x : Word) (hx : x ∈ S) (y : Word) (hy : y ∈ S) : rowOverlap x y ≠ 1 := by
  intro hxy
  have hex : (∑ i, entry x i * entry y i) ≠ 0 := by rw [inner_row, hxy]; decide
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hex
  rw [entry_mul] at hi
  have hxyi : x i = true ∧ y i = true := by
    by_contra hn
    simp [hn] at hi
  obtain ⟨z, hzs, hzy, hzodd⟩ := another_odd S (fun t => rowOverlap x t * entry t i)
    y hy (mixed_even S h x i) (by simp [hxy, entry, pairMismatch, hxyi.2])
  have hzi : z i = true := by
    cases e : z i
    · simp [entry, pairMismatch, e] at hzodd
    · rfl
  have hxz := odd_overlap S h hx hzs (fun hd => hzodd (dvd_mul_of_dvd_left hd _))
  obtain ⟨w, hws, hwx, hwodd⟩ := another_odd S (fun t => rowOverlap y t * rowOverlap z t)
    x hx (square_even S h y z) (by rw [overlap_symm y x, overlap_symm z x, hxy, hxz]; decide)
  have hyw := odd_overlap S h hy hws (fun hd => hwodd (dvd_mul_of_dvd_left hd _))
  have hzw := odd_overlap S h hzs hws (fun hd => hwodd (dvd_mul_of_dvd_right hd _))
  have hxw := overlap_le S h hx hws (Ne.symm hwx)
  have hyz := overlap_le S h hy hzs (Ne.symm hzy)
  have hsum := four_rows x y z w i hxyi.1 hxyi.2 hzi
  rw [h.2.1 x hx, h.2.1 y hy, h.2.1 z hzs, h.2.1 w hws, hxy, hxz, hyw, hzw] at hsum
  omega

end FirstSolve.Astra

/-! ## 20. Incompatible Gram sums -/

/-! The two Gram matrices have the same sum of squares. Their prescribed
degrees and the absence of contacts force incompatible bounds on this sum. -/
namespace FirstSolve.Astra
set_option maxHeartbeats 800000

theorem column_total (S : Finset Word) (h : MatrixConditions S) (i : Fin 28) :
    ∑ x ∈ S, entry x i = 20 := by
  rw [← h.2.2.2.1 i, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases e : x i <;> simp [entry, pairMismatch, e]

theorem colGram_total (S : Finset Word) (h : MatrixConditions S) (i : Fin 28) :
    ∑ j, colGram S i j = 200 := by
  unfold colGram
  rw [Finset.sum_comm]
  calc
    _ = ∑ x ∈ S, entry x i * 10 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.mul_sum, entry_sum, h.2.1 x hx]
    _ = 200 := by rw [← Finset.sum_mul, column_total S h]; decide

theorem rowGram_total (S : Finset Word) (h : MatrixConditions S)
    (x : Word) (hx : x ∈ S) : ∑ y ∈ S, rowOverlap x y = 200 := by
  simp only [← inner_row]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, column_total S h]
  rw [← Finset.sum_mul, entry_sum, h.2.1 x hx]
  decide

theorem rowGram_squares (S : Finset Word) (h : MatrixConditions S)
    (x : Word) (hx : x ∈ S) : ∑ y ∈ S, rowOverlap x y ^ 2 = 800 := by
  classical
  have he : (∑ y ∈ S, (rowOverlap x y ^ 2 + 8)) =
      ∑ y ∈ S, (6 * rowOverlap x y + if y = x then 48 else 0) := by
    apply Finset.sum_congr rfl
    intro y hy
    by_cases e : y = x
    · subst y
      rw [overlap_self, h.2.1 x hx]
      simp
    · rw [ite_eq_right e]
      rcases h.2.2.1 x hx y hy (Ne.symm e) with ho | ho | ho
      · exact (no_contact S h x hx y hy ho).elim
      · rw [ho]; decide
      · rw [ho]; decide
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, rowGram_total S h x hx,
    Finset.sum_const, h.1, smul_eq_mul, Finset.sum_ite_eq', ite_eq_left hx] at he
  omega

theorem gap_six_seven (t : ℕ) : 13 * t ≤ t ^ 2 + 42 := by
  have h : 13 * (t : ℤ) ≤ (t : ℤ) ^ 2 + 42 := by
    by_cases h6 : (t : ℤ) ≤ 6
    · nlinarith [sq_nonneg ((t : ℤ) - 6)]
    · have h7 : 7 ≤ (t : ℤ) := by omega
      nlinarith [sq_nonneg ((t : ℤ) - 7)]
  exact_mod_cast h

theorem colGram_squares (S : Finset Word) (h : MatrixConditions S) (i : Fin 28) :
    1606 ≤ ∑ j, colGram S i j ^ 2 := by
  have he : (∑ j, (13 * colGram S i j + if j = i then 182 else 0)) ≤
      ∑ j, (colGram S i j ^ 2 + 42) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : j = i
    · subst j
      rw [colGram_diag S h]
      simp
    · rw [ite_eq_right e, add_zero]
      exact gap_six_seven _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, colGram_total S h,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  omega

/-- Contract one mixed product first along rows, then along columns. -/
theorem trace_swap (S : Finset Word) :
    (∑ x ∈ S, ∑ y ∈ S, rowOverlap x y ^ 2) =
      ∑ i, ∑ j, colGram S i j ^ 2 := by
  calc
    _ = ∑ x ∈ S, ∑ i, entry x i * ∑ y ∈ S, rowOverlap x y * entry y i := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      calc
        _ = rowOverlap x y * ∑ i, entry x i * entry y i := by rw [inner_row, pow_two]
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Nat.mul_left_comm _ _ _
    _ = ∑ i, ∑ j, colGram S j i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mixed_gram, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = (∑ x ∈ S, entry x j * entry x i) * colGram S j i := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          rw [← Nat.mul_assoc, Nat.mul_comm (entry x i) (entry x j)]
        _ = _ := (pow_two _).symm
    _ = _ := Finset.sum_comm

theorem matrix_exclusion (S : Finset Word) (h : MatrixConditions S) : False := by
  have hr : (∑ x ∈ S, ∑ y ∈ S, rowOverlap x y ^ 2) = 44800 := by
    calc
      _ = ∑ _x ∈ S, (800 : ℕ) := Finset.sum_congr rfl (rowGram_squares S h)
      _ = 44800 := by simp [h.1]
  have hc : 44968 ≤ ∑ i, ∑ j, colGram S i j ^ 2 := by
    calc
      44968 = ∑ _i : Fin 28, (1606 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => colGram_squares S h i
  rw [← trace_swap, hr] at hc
  omega

end FirstSolve.Astra

/-! ## 21. The upper bound in standard Hamming distance -/

/-! An unconditional upper bound for arbitrary binary codes of length 28. -/
namespace FirstSolve

theorem binary_code_28_12 (C : Finset (Fin 28 → Bool))
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ distN x y) :
    C.card ≤ 287 :=
  Astra.bound_of_matrix_exclusion Astra.matrix_exclusion C hm

theorem hamming_bound_28_12 (C : Finset (Fin 28 → Bool))
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      12 ≤ (Finset.univ.filter (fun i : Fin 28 => x i ≠ y i)).card) :
    C.card ≤ 287 := by
  apply binary_code_28_12
  intro x hx y hy hne
  have he : distN x y = (Finset.univ.filter (fun i : Fin 28 => x i ≠ y i)).card := by
    unfold distN
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i = y i <;> simp [h, pairMismatch]
  rw [he]
  exact hm x hx y hy hne

end FirstSolve

/-! ## 22. Completing a hypothetical 287-word code by its bitwise sum -/

namespace FirstSolve.OddStep

set_option maxHeartbeats 600000

/-- For signs, the number of minus signs determines both sum and product. -/
theorem sign_data (f : Word → ℚ) (hs : ∀ x, f x = 1 ∨ f x = -1)
    (C : Finset Word) :
    ∃ r : ℕ, (∑ x ∈ C, f x) = (C.card : ℚ) - 2*r ∧
      (∏ x ∈ C, f x) = (-1 : ℚ)^r := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert a C ha ih =>
    obtain ⟨r, hr, hp⟩ := ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hr, hp]
    rcases hs a with h | h
    · refine ⟨r, ?_, ?_⟩ <;> rw [h] <;> push_cast <;> ring
    · refine ⟨r + 1, ?_, ?_⟩ <;> rw [h] <;> push_cast <;> ring

theorem sign_bound (C : Finset Word) (hc : C.card = 287)
    (f : Word → ℚ) (hs : ∀ x, f x = 1 ∨ f x = -1) :
    (1 ≤ (∑ x ∈ C, f x)^2) ∧
    ((∑ x ∈ C, f x)^2 = 1 → (∑ x ∈ C, f x) + (∏ x ∈ C, f x) = 0) := by
  obtain ⟨r, hr, hp⟩ := sign_data f hs C
  rw [hr, hp, hc]
  norm_num only [Nat.cast_ofNat]
  rcases show r ≤ 142 ∨ r = 143 ∨ r = 144 ∨ 145 ≤ r by omega with h|h|h|h
  · have hb : (r : ℚ) ≤ 142 := by exact_mod_cast h
    have he : 1 < (287 - 2*(r : ℚ))^2 := by nlinarith
    exact ⟨he.le, fun e => False.elim ((ne_of_gt he) e)⟩
  · subst r
    norm_num
  · subst r
    norm_num
  · have hb : (145 : ℚ) ≤ r := by exact_mod_cast h
    have he : 1 < (287 - 2*(r : ℚ))^2 := by nlinarith
    exact ⟨he.le, fun e => False.elim ((ne_of_gt he) e)⟩

def missing (C : Finset Word) : Word :=
  fun i => decide ((∏ x ∈ C, bitSign (x i)) = -1)

theorem sign_bit (x : Word) (i : Fin 28) :
    bitSign (x i) = 1 ∨ bitSign (x i) = -1 := by
  cases x i <;> simp [bitSign]

theorem missing_sign (C : Finset Word) (i : Fin 28) :
    bitSign (missing C i) = ∏ x ∈ C, bitSign (x i) := by
  obtain ⟨r, hr, h⟩ := sign_data (fun x => bitSign (x i)) (fun x => sign_bit x i) C
  have hpm : (-1 : ℚ)^r = 1 ∨ (-1 : ℚ)^r = -1 := by
    clear h hr
    induction r with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      rcases ih with hn | hn <;> simp [hn]
  unfold missing
  rw [h]
  rcases hpm with hp | hp <;> norm_num [hp, bitSign]

def Character (C : Finset Word) (f : Word → ℚ) : Prop :=
  (∀ x, f x = 1 ∨ f x = -1) ∧ f (missing C) = ∏ x ∈ C, f x

theorem bit_character (C : Finset Word) (i : Fin 28) :
    Character C (fun x => bitSign (x i)) :=
  ⟨fun x => sign_bit x i, missing_sign C i⟩

theorem Character.mul {C : Finset Word} {f g : Word → ℚ}
    (hf : Character C f) (hg : Character C g) :
    Character C (fun x => f x * g x) := by
  constructor
  · intro x
    rcases hf.1 x with h|h <;> rcases hg.1 x with h'|h' <;> simp [h, h']
  · simp only [hf.2, hg.2, Finset.prod_mul_distrib]

def Valid (C : Finset Word) (f : Word → ℚ) : Prop :=
  (∀ x, f x = 0) ∨ Character C f

theorem pair_valid (C : Finset Word) (p : Fin 28 × Fin 28) :
    Valid C (pairFeature p) := by
  by_cases h : p.1 = p.2
  · exact Or.inl fun x => by simp [pairFeature, h]
  · right
    have he : pairFeature p = fun x => bitSign (x p.1) * bitSign (x p.2) := by
      funext x
      simp [pairFeature, h]
    rw [he]
    exact (bit_character C p.1).mul (bit_character C p.2)

theorem triple_valid (C : Finset Word) (p : Fin 28 × Fin 28 × Fin 28) :
    Valid C (tripleFeature p) := by
  by_cases h : p.1 = p.2.1 ∨ p.1 = p.2.2 ∨ p.2.1 = p.2.2
  · exact Or.inl fun x => by simp [tripleFeature, h]
  · right
    have he : tripleFeature p =
        fun x => bitSign (x p.1) * bitSign (x p.2.1) * bitSign (x p.2.2) := by
      funext x
      simp [tripleFeature, h]
    rw [he]
    exact ((bit_character C p.1).mul (bit_character C p.2.1)).mul (bit_character C p.2.2)

theorem valid_bound (C : Finset Word) (hc : C.card = 287)
    (f : Word → ℚ) (hf : Valid C f) :
    f (missing C)^2 ≤ (∑ x ∈ C, f x)^2 ∧
    ((∑ x ∈ C, f x)^2 = f (missing C)^2 → (∑ x ∈ C, f x) + f (missing C) = 0) := by
  rcases hf with hz|h
  · simp [hz]
  · have e : f (missing C)^2 = 1 := by
      rcases h.1 (missing C) with h'|h' <;> norm_num [h']
    rw [e, h.2]
    exact sign_bound C hc f h.1

def Tight (C : Finset Word) (K : Word → Word → ℚ) : Prop :=
  K (missing C) (missing C) ≤ ∑ x ∈ C, ∑ y ∈ C, K x y ∧
  ((∑ x ∈ C, ∑ y ∈ C, K x y) = K (missing C) (missing C) →
    ∀ x, (∑ y ∈ C, K x y) + K x (missing C) = 0)

theorem tight_kernel_odd {ι : Type*} [Fintype ι] (C : Finset Word) (hc : C.card = 287)
    (f : ι → Word → ℚ) (hf : ∀ i, Valid C (f i)) :
    Tight C (fun x y => ∑ i, f i x * f i y) := by
  have hs : (∑ x ∈ C, ∑ y ∈ C, ∑ i, f i x * f i y) = ∑ i, (∑ x ∈ C, f i x)^2 := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hb := fun i => valid_bound C hc (f i) (hf i)
  unfold Tight
  rw [hs]
  simp only [← pow_two]
  refine ⟨Finset.sum_le_sum (fun i _ => (hb i).1), ?_⟩
  intro he x
  have hz : (∑ i, ((∑ y ∈ C, f i y)^2 - f i (missing C)^2)) = 0 := by
    rw [Finset.sum_sub_distrib, he, sub_self]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  have ht := sum_zero_term Finset.univ
    (fun j => (∑ y ∈ C, f j y)^2 - f j (missing C)^2)
    (fun j _ => sub_nonneg.mpr (hb j).1) hz i hi
  rw [← Finset.mul_sum, ← mul_add, (hb i).2 (sub_eq_zero.mp ht), mul_zero]

end FirstSolve.OddStep

/-! ## 23. Saturation of the odd-cardinality inequalities -/

namespace FirstSolve.OddStep

set_option maxHeartbeats 700000

theorem Tight.add {C : Finset Word} {f g : Word → Word → ℚ}
    (hf : Tight C f) (hg : Tight C g) : Tight C (fun x y => f x y + g x y) := by
  unfold Tight
  simp only [Finset.sum_add_distrib]
  refine ⟨add_le_add hf.1 hg.1, ?_⟩
  intro he x
  have h1 : (∑ u ∈ C, ∑ v ∈ C, f u v) = f (missing C) (missing C) := by
    linarith [hf.1, hg.1]
  have h2 : (∑ u ∈ C, ∑ v ∈ C, g u v) = g (missing C) (missing C) := by
    linarith [hf.1, hg.1]
  linarith [hf.2 h1 x, hg.2 h2 x]

theorem Tight.scale {C : Finset Word} {f : Word → Word → ℚ}
    (hf : Tight C f) (a : ℚ) (ha : 0 < a) : Tight C (fun x y => a * f x y) := by
  unfold Tight
  simp only [← Finset.mul_sum]
  refine ⟨mul_le_mul_of_nonneg_left hf.1 ha.le, ?_⟩
  intro he x
  rw [← mul_add, hf.2 (mul_left_cancel₀ ha.ne' he) x, mul_zero]

theorem tight_LP (C : Finset Word) (hc : C.card = 287) :
    Tight C (fun x y => LPPoly (distN x y) - 1) := by
  have h1 : Tight C moment := by
    unfold moment qsign
    simp only [← bitSign_mul]
    exact tight_kernel_odd C hc (fun i x => bitSign (x i))
      (fun i => Or.inr (bit_character C i))
  have h2 : Tight C tuple2 := by
    have hp := tight_kernel_odd C hc pairFeature (pair_valid C)
    simpa only [pairFeature_kernel] using hp
  have h3 : Tight C tuple3 := by
    have ht := tight_kernel_odd C hc tripleFeature (triple_valid C)
    simpa only [tripleFeature_kernel] using ht
  have hfun : (fun x y => LPPoly (distN x y) - 1) =
      (fun x y => (11/16)*moment x y + (1/12)*tuple2 x y + (1/96)*tuple3 x y) := by
    funext x y
    rw [LPPoly, distN_cast, K1_moment, K2_tuple, K3_tuple]
    ring
  rw [hfun]
  exact ((h1.scale (11/16) (by norm_num)).add
    (h2.scale (1/12) (by norm_num))).add (h3.scale (1/96) (by norm_num))

theorem saturated (C : Finset Word) (hc : C.card = 287) (hm : Astra.Good C)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) :
    (∑ x ∈ C, ∑ y ∈ C, LPPoly (distN x y)) = (C.card : ℚ)*288 ∧
    ∀ x, (∑ y ∈ C, LPPoly (distN x y)) + LPPoly (distN x (missing C)) = 288 := by
  have ht := tight_LP C hc
  unfold Tight at ht
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, distN_self, Nat.cast_zero, LP_zero_value, hc, Nat.cast_ofNat] at ht
  have hu := even_code_sum_upper C hm he
  rw [hc] at hu ⊢
  norm_num only [Nat.cast_ofNat] at hu ⊢
  refine ⟨by linarith [ht.1], ?_⟩
  intro x
  have hz := ht.2 (by linarith [ht.1]) x
  linarith

theorem missing_root (C : Finset Word) (hc : C.card = 287) (hm : Astra.Good C)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) (x : Word) (hx : x ∈ C) :
    LPPoly (distN x (missing C)) = 0 := by
  classical
  obtain ⟨hs, ht⟩ := saturated C hc hm he
  let g := fun u => (288 : ℚ) - ∑ y ∈ C, LPPoly (distN u y)
  have hn : ∀ u ∈ C, 0 ≤ g u := by
    intro u hu
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ y ∈ C, (if u = y then (288 : ℚ) else 0) := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases h : u = y
        · subst y
          simp only [distN_self, Nat.cast_zero, LP_zero_value, ite_true, le_refl]
        · rw [ite_eq_right h]
          exact LP_nonpos _ (hm u hu y hy h) (distN_le u y) (he u hu y hy)
      _ = 288 := by rw [Finset.sum_ite_eq, ite_eq_left hu]
  have hz : ∑ u ∈ C, g u = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hs, sub_self]
  have hr := sum_zero_term C g hn hz x hx
  unfold g at hr
  linarith [ht x]

theorem missing_min (C : Finset Word) (hc : C.card = 287) (hm : Astra.Good C)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) (x : Word) (hx : x ∈ C) :
    12 ≤ distN x (missing C) := by
  have h := missing_root C hc hm he x hx
  rw [LP_factor, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, mul_eq_zero] at h
  have h' : (12 : ℚ) ≤ (distN x (missing C) : ℚ) := by
    rcases h with ((h|h)|h)|h <;> linarith
  exact_mod_cast h'

theorem symm_dist (x y : Word) : distN x y = distN y x := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [pairMismatch, eq_comm]

theorem complete (C : Finset Word) (hc : C.card = 287) (hm : Astra.Good C)
    (he : ∀ x ∈ C, ∀ y ∈ C, distN x y % 2 = 0) :
    ∃ D : Finset Word, D.card = 288 ∧ Astra.Good D := by
  classical
  have hn : missing C ∉ C := by
    intro h
    have hb := missing_min C hc hm he _ h
    rw [distN_self] at hb
    omega
  refine ⟨insert (missing C) C, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hn, hc]
  · intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · exact False.elim (hne rfl)
    · rw [symm_dist]
      exact missing_min C hc hm he y hy
    · exact missing_min C hc hm he x hx
    · exact hm x hx y hy hne

end FirstSolve.OddStep

/-! ## 24. Upper bound after completing the odd case -/

namespace FirstSolve

theorem size_bound_286 (C : Finset Word) (hm : Astra.Good C) : C.card ≤ 286 := by
  have hb := binary_code_28_12 C hm
  by_contra hn
  have hc : C.card = 287 := by omega
  obtain ⟨D, hd, hm', he, _⟩ := Astra.parity_reduction C hm
  obtain ⟨E, he', hE⟩ := OddStep.complete D (hd.trans hc) hm' he
  have hu := binary_code_28_12 E hE
  omega

theorem hamming_bound_28_12_286 (C : Finset (Fin 28 → Bool))
    (hm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 12 ≤ hammingDist x y) : C.card ≤ 286 := by
  apply size_bound_286
  intro x hx y hy hne
  have he : distN x y = (Finset.univ.filter (fun i : Fin 28 => x i ≠ y i)).card := by
    unfold distN
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i = y i <;> simp [h, pairMismatch]
  rw [he]
  exact hm x hx y hy hne

end FirstSolve

private def asBool (b : Fin 2) : Bool := decide (b = 1)

private theorem asBool_inj : Function.Injective asBool := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [asBool]

private def toWord (x : Fin 28 → Fin 2) : Fin 28 → Bool := fun i => asBool (x i)

private theorem toWord_inj : Function.Injective toWord := by
  intro x y h
  funext i
  exact asBool_inj (congrFun h i)

theorem upper : LeapsInBounds.BinaryCode.UpperBound 28 12 286 := by
  intro C hC
  rw [← Finset.card_image_of_injective C toWord_inj]
  apply FirstSolve.hamming_bound_28_12_286
  intro a ha b hb hne
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have eq : hammingDist (toWord x) (toWord y) = hammingDist x y :=
    hammingDist_comp (fun _ => asBool) (fun _ => asBool_inj)
  rw [eq]
  exact hC x hx y hy (fun e => hne (congrArg toWord e))

end LeapsInBounds.Proofs.BinaryCode2812Upper286
