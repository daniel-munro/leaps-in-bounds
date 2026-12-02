module

public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.ZMod

@[expose] public section

/-!
# Counting identities for the 33-vertex book Ramsey problem

The integral adjacency and deficit formulas adapt the approach of
`LeapsInBounds.Proofs.BookRamsey59` to a red page cap of four and a blue cap of ten.
The source for that formalization is <https://doi.org/10.5281/zenodo.24559340>.
-/

namespace LeapsInBounds.Proofs.BookRamsey511

open scoped BigOperators

abbrev V := Fin 33

def deg (A : V → V → ℤ) (i : V) : ℤ :=
  ∑ j, A i j

def common (A : V → V → ℤ) (i j : V) : ℤ :=
  ∑ k, A i k * A k j

def blueAdj (A : V → V → ℤ) (i j : V) : ℤ :=
  if i = j then 0 else 1 - A i j

def dev (A : V → V → ℤ) (i : V) : ℤ :=
  deg A i - 15

def devSum (A : V → V → ℤ) : ℤ :=
  ∑ i, dev A i

def variation (A : V → V → ℤ) : ℤ :=
  ∑ i, (dev A i) ^ 2

def deficit (A : V → V → ℤ) (i j : V) : ℤ :=
  deg A i + deg A j - 21 +
    A i j * (25 - deg A i - deg A j) - common A i j +
    (if i = j then 21 - deg A i else 0)

def rowDeficit (A : V → V → ℤ) (i : V) : ℤ :=
  ∑ j, deficit A i j

/-- A symmetric loopless binary matrix whose two colors satisfy the page caps. -/
structure Avoiding (A : V → V → ℤ) : Prop where
  symm : ∀ i j, A i j = A j i
  loopless : ∀ i, A i i = 0
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  red_cap : ∀ i j, A i j = 1 → common A i j ≤ 4
  blue_cap : ∀ i j, i ≠ j → A i j = 0 → common (blueAdj A) i j ≤ 10

variable {A : V → V → ℤ}

theorem red_ne (h : Avoiding A) {i j : V} (hr : A i j = 1) : i ≠ j := by
  intro he
  subst j
  have hz := h.loopless i
  omega

theorem entry_nonnegative (h : Avoiding A) (i j : V) : 0 ≤ A i j := by
  rcases h.binary i j with hz | ho <;> omega

theorem common_symm (hs : ∀ i j, A i j = A j i) (i j : V) :
    common A i j = common A j i := by
  unfold common
  apply Finset.sum_congr rfl
  intro k _
  rw [hs i k, hs k j]
  ring

theorem deficit_symm (hs : ∀ i j, A i j = A j i) (i j : V) :
    deficit A i j = deficit A j i := by
  by_cases he : i = j
  · subst j
    rfl
  unfold deficit
  rw [ite_eq_right he, ite_eq_right (Ne.symm he), hs i j, common_symm hs i j]
  ring

theorem deficit_diag (h : Avoiding A) (i : V) : deficit A i i = 0 := by
  have hc : common A i i = deg A i := by
    unfold common deg
    apply Finset.sum_congr rfl
    intro k _
    rw [h.symm k i]
    rcases h.binary i k with hb | hb <;> simp [hb]
  unfold deficit
  rw [h.loopless i, hc, ite_eq_left rfl]
  ring

theorem red_common (h : Avoiding A) (i j : V) (hr : A i j = 1) :
    common A i j = 4 - deficit A i j := by
  unfold deficit
  rw [hr, ite_eq_right (red_ne h hr)]
  ring

theorem blue_pair_red_common (i j : V) (hne : i ≠ j) (hb : A i j = 0) :
    common A i j = 9 + dev A i + dev A j - deficit A i j := by
  unfold dev deficit
  rw [hb, ite_eq_right hne]
  ring

theorem blue_common_on_pair (h : Avoiding A) (i j : V) (hne : i ≠ j) :
    common (blueAdj A) i j = 31 - deg A i - deg A j + 2 * A i j + common A i j := by
  have hterm (k : V) : blueAdj A i k * blueAdj A k j =
      1 - A i k - A j k + A i k * A k j -
        (if k = i then 1 - A i j else 0) - (if k = j then 1 - A i j else 0) := by
    by_cases hi : k = i
    · subst k
      simp [blueAdj, hne, h.loopless, h.symm j i]
    · by_cases hj : k = j
      · subst k
        simp [blueAdj, hne, Ne.symm hne, h.loopless]
      · simp only [blueAdj, ite_eq_right (Ne.symm hi), ite_eq_right hj, ite_eq_right hi,
          h.symm k j]
        ring
  unfold common deg
  rw [show (∑ k, blueAdj A i k * blueAdj A k j) = _ from
    Finset.sum_congr rfl (fun k _ => hterm k)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp
  ring

theorem deficit_nonnegative (h : Avoiding A) (i j : V) : 0 ≤ deficit A i j := by
  by_cases he : i = j
  · subst j
    simp [deficit_diag h]
  · rcases h.binary i j with hz | ho
    · have hcap := h.blue_cap i j he hz
      rw [blue_common_on_pair h i j he, hz, blue_pair_red_common i j he hz] at hcap
      unfold dev at hcap
      linarith
    · have hcap := h.red_cap i j ho
      rw [red_common h i j ho] at hcap
      omega

theorem row_deficit_nonnegative (h : Avoiding A) (i : V) : 0 ≤ rowDeficit A i :=
  Finset.sum_nonneg (fun j _ => deficit_nonnegative h i j)

theorem clean_deficit_zero (h : Avoiding A) (i : V) (hc : rowDeficit A i = 0) (j : V) :
    deficit A i j = 0 := by
  have hle : deficit A i j ≤ rowDeficit A i :=
    Finset.single_le_sum (fun k _ => deficit_nonnegative h i k) (Finset.mem_univ j)
  exact le_antisymm (hc ▸ hle) (deficit_nonnegative h i j)

theorem common_row_sum (A : V → V → ℤ) (i : V) :
    (∑ j, common A i j) = ∑ k, A i k * deg A k := by
  unfold common deg
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem deficit_row_sum (A : V → V → ℤ) (i : V) :
    rowDeficit A i =
      57 * deg A i + (∑ j, deg A j) - 672 -
      (deg A i) ^ 2 - 2 * (∑ j, A i j * deg A j) := by
  have hs : (∑ j, A i j) = deg A i := rfl
  have hc := common_row_sum A i
  unfold rowDeficit deficit
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hs, hc]
  simp
  ring

theorem dev_sum_eq (A : V → V → ℤ) :
    devSum A = (∑ i, deg A i) - 495 := by
  unfold devSum dev
  rw [Finset.sum_sub_distrib]
  norm_num

theorem weighted_dev_sum (A : V → V → ℤ) (i : V) :
    (∑ j, A i j * dev A j) =
      (∑ j, A i j * deg A j) - 15 * deg A i := by
  unfold dev
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ j, A i j * deg A j) - deg A i * 15 = _
  ring

theorem dev_row_identity (A : V → V → ℤ) (i : V) :
    rowDeficit A i = devSum A + 3 - 3 * dev A i - (dev A i) ^ 2 -
      2 * (∑ j, A i j * dev A j) := by
  rw [deficit_row_sum, dev_sum_eq, weighted_dev_sum]
  unfold dev
  ring

theorem sum_weighted_dev (hs : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, A i j * dev A j) = 15 * devSum A + variation A := by
  calc
    (∑ i, ∑ j, A i j * dev A j) = ∑ j, deg A j * dev A j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      congr 1
      unfold deg
      exact Finset.sum_congr rfl (fun i _ => hs i j)
    _ = ∑ j, (15 * dev A j + (dev A j) ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold dev
      ring
    _ = _ := by
      simp only [devSum, variation, Finset.sum_add_distrib, Finset.mul_sum]

/-- The total vertex deficit is the ordered-pair budget. -/
theorem global_deficit_sum (hs : ∀ i j, A i j = A j i) :
    (∑ i, rowDeficit A i) = 3 * (33 - variation A) := by
  rw [show (∑ i, rowDeficit A i) = _ from
    Finset.sum_congr rfl (fun i _ => dev_row_identity A i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [sum_weighted_dev hs]
  change 33 * devSum A + 33 * 3 - 3 * devSum A - variation A -
    2 * (15 * devSum A + variation A) = _
  ring

theorem variation_le (h : Avoiding A) : variation A ≤ 33 := by
  have hsum : 0 ≤ ∑ i, rowDeficit A i :=
    Finset.sum_nonneg (fun i _ => row_deficit_nonnegative h i)
  rw [global_deficit_sum h.symm] at hsum
  omega

theorem clean_of_variation_eq (h : Avoiding A) (he : variation A = 33) (i : V) :
    rowDeficit A i = 0 := by
  have hi : rowDeficit A i ≤ ∑ j, rowDeficit A j :=
    Finset.single_le_sum (fun j _ => row_deficit_nonnegative h j) (Finset.mem_univ i)
  rw [global_deficit_sum h.symm, he] at hi
  exact le_antisymm (by omega) (row_deficit_nonnegative h i)

theorem sq_ge_self (z : ℤ) : z ≤ z ^ 2 := by
  by_cases hz : 0 < z
  · have h1 : 0 ≤ z - 1 := by omega
    nlinarith only [mul_nonneg hz.le h1]
  · exact (le_of_not_gt hz).trans (sq_nonneg z)

theorem sq_ge_neg (z : ℤ) : -z ≤ z ^ 2 := by
  simpa only [neg_sq] using sq_ge_self (-z)

theorem devSum_ge_neg_variation (A : V → V → ℤ) : -variation A ≤ devSum A := by
  unfold devSum variation
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum (fun i _ => by simpa using neg_le_neg (sq_ge_neg (dev A i)))

theorem dev_range (h : Avoiding A) (i : V) : -4 ≤ dev A i ∧ dev A i ≤ 3 := by
  have hterm (j : V) : (1 - 2 * A i j) * dev A j ≤ (dev A j) ^ 2 := by
    rcases h.binary i j with hz | ho
    · simpa [hz] using sq_ge_self (dev A j)
    · simpa [ho] using sq_ge_neg (dev A j)
  have hbound (j : V) : (1 - 2 * A i j) * dev A j ≤
      (dev A j) ^ 2 + (if j = i then dev A i - (dev A i) ^ 2 else 0) := by
    by_cases he : j = i
    · subst j
      simp [h.loopless]
    · simpa [he] using hterm j
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ => hbound j)
  simp only [Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib, one_mul,
    mul_assoc, ← Finset.mul_sum] at hsum
  simp at hsum
  change devSum A ≤ variation A + (dev A i - (dev A i) ^ 2) +
    2 * (∑ j, A i j * dev A j) at hsum
  have hr := dev_row_identity A i
  have hn := row_deficit_nonnegative h i
  have hq := variation_le h
  have hlim : 2 * (dev A i) ^ 2 + 2 * dev A i ≤ 36 := by linarith only [hsum, hr, hn, hq]
  constructor
  · by_contra! hlt
    have hm : 0 ≤ -dev A i - 5 := by omega
    nlinarith only [hlim, mul_nonneg hm (show 0 ≤ -dev A i + 4 by omega)]
  · by_contra! hgt
    have hm : 0 ≤ dev A i - 4 := by omega
    nlinarith only [hlim, mul_nonneg hm (show 0 ≤ dev A i + 5 by omega)]

private theorem symmetric_sum_even (hs : ∀ i j, A i j = A j i)
    (hz : ∀ i, A i i = 0) (s : Finset V) :
    ∃ z : ℤ, (∑ i ∈ s, ∑ j ∈ s, A i j) = 2 * z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨z, hz'⟩ := ih
    have hcol : (∑ i ∈ s, A i a) = ∑ i ∈ s, A a i :=
      Finset.sum_congr rfl (fun i _ => hs i a)
    refine ⟨z + ∑ i ∈ s, A a i, ?_⟩
    simp only [Finset.sum_insert ha, hz a, zero_add, Finset.sum_add_distrib]
    rw [hcol, hz']
    ring

theorem degree_sum_even (h : Avoiding A) : ∃ z : ℤ, (∑ i, deg A i) = 2 * z :=
  symmetric_sum_even h.symm h.loopless Finset.univ

private theorem consecutive_product_even (x : ℤ) :
    ∃ z : ℤ, x * (x + 1) = 2 * z := by
  by_cases hx : x % 2 = 0
  · have he : x = 2 * (x / 2) := by omega
    refine ⟨(x / 2) * (x + 1), ?_⟩
    calc
      x * (x + 1) = (2 * (x / 2)) * (x + 1) := congrArg (· * (x + 1)) he
      _ = _ := by ring
  · have he : x + 1 = 2 * (x / 2 + 1) := by omega
    refine ⟨x * (x / 2 + 1), ?_⟩
    calc
      x * (x + 1) = x * (2 * (x / 2 + 1)) := congrArg (x * ·) he
      _ = _ := by ring

theorem row_deficit_even (h : Avoiding A) (i : V) :
    ∃ z : ℤ, rowDeficit A i = 2 * z := by
  obtain ⟨z, hz⟩ := degree_sum_even h
  obtain ⟨w, hw⟩ := consecutive_product_even (dev A i)
  refine ⟨z - 246 - w - dev A i - (∑ j, A i j * dev A j), ?_⟩
  rw [dev_row_identity, dev_sum_eq, hz]
  linear_combination -hw

theorem row_deficit_ge_two (h : Avoiding A) (i : V) (hne : rowDeficit A i ≠ 0) :
    2 ≤ rowDeficit A i := by
  obtain ⟨z, hz⟩ := row_deficit_even h i
  have hn := row_deficit_nonnegative h i
  omega

theorem variation_odd (h : Avoiding A) : variation A % 2 = 1 := by
  classical
  obtain ⟨z, hz⟩ := degree_sum_even h
  choose w hw using (fun i : V => consecutive_product_even (dev A i))
  have hsum : variation A + devSum A = 2 * (∑ i, w i) := by
    calc
      variation A + devSum A = ∑ i, dev A i * (dev A i + 1) := by
        unfold variation devSum
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => hw i)
  rw [dev_sum_eq, hz] at hsum
  omega

/-! ## The clean-vertex commutator

The two ways to parenthesize the cube of the red adjacency matrix give the
deficit commutator. We write out the finite sums to keep the entries explicit.
-/

private def weightedDegree (A : V → V → ℤ) (i : V) : ℤ :=
  ∑ k, A i k * deg A k

private def adjDeficit (A : V → V → ℤ) (i j : V) : ℤ :=
  ∑ k, A i k * deficit A k j

private def deficitAdj (A : V → V → ℤ) (i j : V) : ℤ :=
  ∑ k, deficit A i k * A k j

private theorem common_assoc (A : V → V → ℤ) (i j : V) :
    (∑ k, A i k * common A k j) = ∑ k, common A i k * A k j := by
  unfold common
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem common_expand (A : V → V → ℤ) (i j : V) :
    common A i j = deg A i + deg A j - 21 +
      A i j * (25 - deg A i - deg A j) - deficit A i j +
      (if i = j then 21 - deg A i else 0) := by
  unfold deficit
  ring

private theorem left_common_expand (A : V → V → ℤ) (i j : V) :
    (∑ k, A i k * common A k j) =
      weightedDegree A i + deg A i * (deg A j - 21) +
      (25 - deg A j) * common A i j -
      (∑ k, A i k * A k j * deg A k) - adjDeficit A i j +
      A i j * (21 - deg A j) := by
  have ht (k : V) : A i k * common A k j =
      A i k * deg A k + A i k * (deg A j - 21) +
      (25 - deg A j) * (A i k * A k j) -
      A i k * A k j * deg A k - A i k * deficit A k j +
      (if k = j then A i k * (21 - deg A k) else 0) := by
    rw [common_expand A k j]
    split_ifs <;> ring
  rw [show (∑ k, A i k * common A k j) = _ from
    Finset.sum_congr rfl (fun k _ => ht k)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  simp [weightedDegree, deg, common, adjDeficit]

private theorem right_common_expand (hs : ∀ i j, A i j = A j i) (i j : V) :
    (∑ k, common A i k * A k j) =
      weightedDegree A j + deg A j * (deg A i - 21) +
      (25 - deg A i) * common A i j -
      (∑ k, A i k * A k j * deg A k) - deficitAdj A i j +
      A i j * (21 - deg A i) := by
  have hleft : (∑ k, common A i k * A k j) =
      ∑ k, A j k * common A k i := by
    apply Finset.sum_congr rfl
    intro k _
    rw [common_symm hs i k, hs k j]
    ring
  have htriple : (∑ k, A j k * A k i * deg A k) =
      ∑ k, A i k * A k j * deg A k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hs j k, hs k i]
    ring
  have he : adjDeficit A j i = deficitAdj A i j := by
    unfold adjDeficit deficitAdj
    apply Finset.sum_congr rfl
    intro k _
    rw [hs j k, deficit_symm hs k i]
    ring
  rw [hleft, left_common_expand A j i, htriple, he, common_symm hs j i, hs j i]

private theorem commutator_identity (hs : ∀ i j, A i j = A j i) (i j : V) :
    0 = (deg A i - deg A j) *
      (15 - deg A i - deg A j + 2 * (common A i j + A i j)) -
      rowDeficit A i + rowDeficit A j + 2 * (deficitAdj A i j - adjDeficit A i j) := by
  have h := common_assoc A i j
  rw [left_common_expand A i j, right_common_expand hs i j] at h
  have hi := deficit_row_sum A i
  have hj := deficit_row_sum A j
  change rowDeficit A i = 57 * deg A i + (∑ k, deg A k) - 672 -
    (deg A i)^2 - 2 * weightedDegree A i at hi
  change rowDeficit A j = 57 * deg A j + (∑ k, deg A k) - 672 -
    (deg A j)^2 - 2 * weightedDegree A j at hj
  linear_combination -2 * h + hi - hj

private theorem adj_deficit_bounds (h : Avoiding A) (i j : V) :
    0 ≤ adjDeficit A i j ∧ adjDeficit A i j ≤ rowDeficit A j := by
  unfold adjDeficit rowDeficit
  constructor
  · apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (entry_nonnegative h i k) (deficit_nonnegative h k j)
  · apply Finset.sum_le_sum
    intro k _
    rw [deficit_symm h.symm j k]
    rcases h.binary i k with hb | hb <;> simp [hb, deficit_nonnegative h k j]

/-- A clean endpoint turns the commutator into a bound on the other deficit. -/
theorem clean_commutator_bound (h : Avoiding A) (i j : V)
    (hne : i ≠ j) (hc : rowDeficit A i = 0) :
    |(dev A i - dev A j) *
      (if A i j = 1 then -5 - dev A i - dev A j else 3 + dev A i + dev A j)| ≤
        rowDeficit A j := by
  have hz : deficitAdj A i j = 0 := by
    unfold deficitAdj
    simp [clean_deficit_zero h i hc]
  have hi := commutator_identity h.symm i j
  rw [hc, hz] at hi
  obtain ⟨hl, hu⟩ := adj_deficit_bounds h i j
  have he :
      (dev A i - dev A j) *
        (if A i j = 1 then -5 - dev A i - dev A j else 3 + dev A i + dev A j) =
      2 * adjDeficit A i j - rowDeficit A j := by
    rcases h.binary i j with hb | hr
    · have hp := blue_pair_red_common i j hne hb
      rw [clean_deficit_zero h i hc j, sub_zero] at hp
      rw [hb, hp] at hi
      rw [ite_eq_right (show A i j ≠ 1 by omega)]
      unfold dev at hi ⊢
      linear_combination -hi
    · have hp := red_common h i j hr
      rw [clean_deficit_zero h i hc j, sub_zero] at hp
      rw [hr, hp] at hi
      rw [ite_eq_left hr]
      unfold dev
      linear_combination -hi
  rw [he, abs_le]
  constructor <;> omega

private theorem abs_red_factor_ge_four (u : ℤ) (hlo : -4 ≤ u) (hhi : u ≤ 3)
    (hne : u ≠ 0) : 4 ≤ |u * (5 + u)| := by
  interval_cases u <;> norm_num at *

theorem clean_red_zero_dev_requires_four (h : Avoiding A) {i j : V}
    (hc : rowDeficit A i = 0) (hr : A i j = 1)
    (hd : (dev A i = 0 ∧ dev A j ≠ 0) ∨ (dev A j = 0 ∧ dev A i ≠ 0)) :
    4 ≤ rowDeficit A j := by
  have hb := clean_commutator_bound h i j (red_ne h hr) hc
  rw [ite_eq_left hr] at hb
  rcases hd with ⟨h0, hn⟩ | ⟨h0, hn⟩
  · rw [h0] at hb
    have harg : (0 - dev A j) * (-5 - 0 - dev A j) = dev A j * (5 + dev A j) := by ring
    rw [harg] at hb
    exact (abs_red_factor_ge_four (dev A j) (dev_range h j).1 (dev_range h j).2 hn).trans hb
  · rw [h0] at hb
    have harg : (dev A i - 0) * (-5 - dev A i - 0) = -(dev A i * (5 + dev A i)) := by ring
    rw [harg, abs_neg] at hb
    exact (abs_red_factor_ge_four (dev A i) (dev_range h i).1 (dev_range h i).2 hn).trans hb

theorem no_clean_opposite_one (h : Avoiding A) {i j : V}
    (hci : rowDeficit A i = 0) (hcj : rowDeficit A j = 0)
    (hdi : dev A i = 1) (hdj : dev A j = -1) : False := by
  have hne : i ≠ j := by
    intro he
    subst j
    omega
  have hb := clean_commutator_bound h i j hne hci
  rw [hcj, hdi, hdj] at hb
  by_cases hr : A i j = 1 <;> norm_num [hr] at hb
/-- Recover a simple graph from a valid red adjacency matrix. -/
def matrixGraph (h : Avoiding A) : SimpleGraph V where
  Adj i j := A i j = 1
  symm := ⟨fun i j he => (h.symm j i).trans he⟩
  loopless := ⟨fun i he => by
    have hz := h.loopless i
    omega⟩

instance matrixGraphDecidableAdj (h : Avoiding A) :
    DecidableRel (matrixGraph h).Adj :=
  fun i j => inferInstanceAs (Decidable (A i j = 1))

@[simp] theorem matrixGraph_adj (h : Avoiding A) (i j : V) :
    (matrixGraph h).Adj i j ↔ A i j = 1 := Iff.rfl

open LeapsInBounds.BookRamsey

/-- The integral adjacency matrix of a graph on the 33 vertices. -/
noncomputable def graphMatrix (G : SimpleGraph V) (i j : V) : ℤ := by
  classical
  exact if G.Adj i j then 1 else 0

@[simp] theorem graphMatrix_one_iff (G : SimpleGraph V) (i j : V) :
    graphMatrix G i j = 1 ↔ G.Adj i j := by
  classical
  by_cases ha : G.Adj i j <;> simp [graphMatrix, ha]

@[simp] theorem graphMatrix_zero_iff (G : SimpleGraph V) (i j : V) :
    graphMatrix G i j = 0 ↔ ¬G.Adj i j := by
  classical
  by_cases ha : G.Adj i j <;> simp [graphMatrix, ha]

theorem graphMatrix_symm (G : SimpleGraph V) (i j : V) :
    graphMatrix G i j = graphMatrix G j i := by
  classical
  unfold graphMatrix
  by_cases ha : G.Adj i j
  · simp [ha, G.adj_symm ha]
  · have hnot : ¬ G.Adj j i := fun hh => ha (G.adj_symm hh)
    simp [ha, hnot]

theorem graphMatrix_compl (G : SimpleGraph V) :
    blueAdj (graphMatrix G) = graphMatrix Gᶜ := by
  classical
  funext i j
  by_cases he : i = j
  · subst j
    simp [blueAdj, graphMatrix]
  · by_cases ha : G.Adj i j <;> simp [blueAdj, graphMatrix, he, ha, SimpleGraph.compl_adj]

theorem hasBook_of_common_ge {m : ℕ} (G : SimpleGraph V) (i j : V) (ha : G.Adj i j)
    (hm : (m : ℤ) ≤ common (graphMatrix G) i j) : HasBook G m := by
  classical
  let pages := Finset.univ.filter (fun k : V => G.Adj i k ∧ G.Adj j k)
  have hcount : common (graphMatrix G) i j = (pages.card : ℤ) := by
    unfold common
    calc
      (∑ k : V, graphMatrix G i k * graphMatrix G k j) =
          ∑ k : V, if G.Adj i k ∧ G.Adj j k then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        have hs : G.Adj k j ↔ G.Adj j k := ⟨G.adj_symm, G.adj_symm⟩
        by_cases hi : G.Adj i k <;> by_cases hj : G.Adj j k <;>
          simp [graphMatrix, hi, hj, hs]
      _ = (pages.card : ℤ) := by
        rw [← Finset.sum_filter]
        simp [pages]
  rw [hcount] at hm
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (show m ≤ pages.card by exact_mod_cast hm)
  exact ⟨i, j, ha, s, hcard, fun w hw => (Finset.mem_filter.mp (hs hw)).2⟩

/-- A graph avoiding the two books yields a matrix satisfying the page caps. -/
theorem avoiding_graphMatrix (G : SimpleGraph V) (hr : ¬ HasBook G 5)
    (hb : ¬ HasBook Gᶜ 11) : Avoiding (graphMatrix G) := by
  refine ⟨graphMatrix_symm G, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j
    classical
    by_cases h : G.Adj i j <;> simp [graphMatrix, h]
  · intro i j he
    by_contra! hcount
    exact hr (hasBook_of_common_ge G i j ((graphMatrix_one_iff G i j).mp he) (by omega))
  · intro i j hne he
    by_contra! hcount
    rw [graphMatrix_compl] at hcount
    exact hb (hasBook_of_common_ge Gᶜ i j ⟨hne, (graphMatrix_zero_iff G i j).mp he⟩
      (by omega))

theorem upperBound_of_no_avoiding (h : ∀ A : V → V → ℤ, ¬ Avoiding A) :
    UpperBound 5 11 33 := by
  classical
  intro G
  by_cases hr : HasBook G 5
  · exact Or.inl hr
  · right
    by_contra hb
    exact h (graphMatrix G) (avoiding_graphMatrix G hr hb)

end LeapsInBounds.Proofs.BookRamsey511

/-!
# The common red neighbors of a large-degree red edge

The proof uses inclusion–exclusion around a red triangle. If a red edge of
degree sum at least thirty had two common neighbors joined by a blue edge,
the four common red neighbors would require twenty-four distinct neighbors
outside a thirteen-vertex set.
-/

namespace LeapsInBounds.Proofs.BookRamsey511

open scoped BigOperators

private def redNeighbors (A : V → V → ℤ) (i : V) : Finset V :=
  Finset.univ.filter (fun j => A i j = 1)

private def blueNeighbors (A : V → V → ℤ) (i : V) : Finset V :=
  Finset.univ.filter (fun j => i ≠ j ∧ A i j = 0)

private def redCommon (A : V → V → ℤ) (i j : V) : Finset V :=
  redNeighbors A i ∩ redNeighbors A j

private def blueCommon (A : V → V → ℤ) (i j : V) : Finset V :=
  blueNeighbors A i ∩ blueNeighbors A j

@[simp] private theorem mem_redNeighbors {A : V → V → ℤ} {i j : V} :
    j ∈ redNeighbors A i ↔ A i j = 1 := by simp [redNeighbors]

@[simp] private theorem mem_blueNeighbors {A : V → V → ℤ} {i j : V} :
    j ∈ blueNeighbors A i ↔ i ≠ j ∧ A i j = 0 := by simp [blueNeighbors]

@[simp] private theorem mem_redCommon {A : V → V → ℤ} {i j k : V} :
    k ∈ redCommon A i j ↔ A i k = 1 ∧ A j k = 1 := by simp [redCommon]

@[simp] private theorem mem_blueCommon {A : V → V → ℤ} {i j k : V} :
    k ∈ blueCommon A i j ↔ (i ≠ k ∧ A i k = 0) ∧ (j ≠ k ∧ A j k = 0) := by
  simp [blueCommon]

private def ind (s : Finset V) (i : V) : ℤ := if i ∈ s then 1 else 0

private theorem sum_ind (s : Finset V) : (∑ i, ind s i) = (s.card : ℤ) := by
  unfold ind
  rw [← Finset.sum_filter]
  simp

private theorem card_redNeighbors {A : V → V → ℤ} (h : Avoiding A) (i : V) :
    ((redNeighbors A i).card : ℤ) = deg A i := by
  rw [← sum_ind, deg]
  apply Finset.sum_congr rfl
  intro j _
  rcases h.binary i j with hj | hj <;> simp [ind, hj]

private theorem card_redCommon {A : V → V → ℤ} (h : Avoiding A) (i j : V) :
    ((redCommon A i j).card : ℤ) = common A i j := by
  rw [← sum_ind, common]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.symm k j]
  rcases h.binary i k with hi | hi <;>
    rcases h.binary j k with hj | hj <;> simp [ind, hi, hj]

private theorem blueAdj_symm {A : V → V → ℤ} (h : Avoiding A) (i j : V) :
    blueAdj A i j = blueAdj A j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp [blueAdj, hij, Ne.symm hij, h.symm i j]

private theorem blueAdj_eq_ind {A : V → V → ℤ} (h : Avoiding A) (i j : V) :
    blueAdj A i j = ind (blueNeighbors A i) j := by
  by_cases hij : i = j
  · subst j
    simp [blueAdj, ind]
  · rcases h.binary i j with hj | hj <;> simp [blueAdj, ind, hij, hj]

private theorem card_blueCommon {A : V → V → ℤ} (h : Avoiding A) (i j : V) :
    ((blueCommon A i j).card : ℤ) = common (blueAdj A) i j := by
  rw [← sum_ind, common]
  apply Finset.sum_congr rfl
  intro k _
  rw [blueAdj_symm h k j, blueAdj_eq_ind h i k, blueAdj_eq_ind h j k]
  by_cases hi : k ∈ blueNeighbors A i <;> by_cases hj : k ∈ blueNeighbors A j <;>
    simp only [ind, blueCommon, Finset.mem_inter, hi, hj, true_and, false_and,
      and_false, ite_true, ite_false, zero_mul, mul_zero, one_mul]

/-- Inclusion–exclusion counts every vertex once using three red
neighborhoods and the common blue neighborhood of the triangle. -/
private theorem triangle_neighborhoods {A : V → V → ℤ} (h : Avoiding A)
    {a b c : V} (hab : A a b = 1) (hac : A a c = 1) (hbc : A b c = 1) :
    deg A a + deg A b + deg A c +
        ((redNeighbors A c ∩ redCommon A a b).card : ℤ) +
        ((blueNeighbors A c ∩ blueCommon A a b).card : ℤ) =
      33 + common A a b + common A a c + common A b c := by
  have hba := (h.symm b a).trans hab
  have hca := (h.symm c a).trans hac
  have hcb := (h.symm c b).trans hbc
  have hpoint (k : V) :
      ind (redNeighbors A a) k + ind (redNeighbors A b) k + ind (redNeighbors A c) k +
        ind (redNeighbors A c ∩ redCommon A a b) k +
        ind (blueNeighbors A c ∩ blueCommon A a b) k =
      1 + ind (redCommon A a b) k + ind (redCommon A a c) k + ind (redCommon A b c) k := by
    rcases eq_or_ne k a with rfl | ha
    · simp [ind, h.loopless, hba, hca]
    rcases eq_or_ne k b with rfl | hb
    · simp [ind, h.loopless, hab, hcb]
    rcases eq_or_ne k c with rfl | hc
    · simp [ind, h.loopless, hac, hbc]
    rcases h.binary a k with ha' | ha' <;>
      rcases h.binary b k with hb' | hb' <;>
      rcases h.binary c k with hc' | hc' <;>
      simp [ind, ha', hb', hc', Ne.symm ha, Ne.symm hb, Ne.symm hc]
  have hsum := Finset.sum_congr (show (Finset.univ : Finset V) = Finset.univ from rfl)
    (fun k _ => hpoint k)
  simp only [Finset.sum_add_distrib, sum_ind, card_redNeighbors h, card_redCommon h] at hsum
  simpa using hsum

/-- Common red neighbors of a red edge of degree sum at least thirty form
a red clique, and each has a deviation at most minus three minus the
deviations of the two ends of the edge. -/
theorem common_red_clique {A : V → V → ℤ} (h : Avoiding A) {a b : V}
    (hab : A a b = 1) (hs : 0 ≤ dev A a + dev A b) :
    (∀ c d : V, A a c = 1 → A b c = 1 → A a d = 1 → A b d = 1 →
      c ≠ d → A c d = 1) ∧
    (∀ c : V, A a c = 1 → A b c = 1 → dev A c ≤ -3 - dev A a - dev A b) := by
  let C := redCommon A a b
  let F := blueCommon A a b
  let P : Finset V := {a, b}
  let inside (c : V) := redNeighbors A c ∩ C
  let near (c : V) := redNeighbors A c ∩ F
  let outside (c : V) := redNeighbors A c \ (P ∪ C ∪ F)
  have hab_ne := red_ne h hab
  have hP : P.card = 2 := Finset.card_pair hab_ne
  have hC : (C.card : ℤ) = 4 - deficit A a b :=
    (card_redCommon h a b).trans (red_common h a b hab)
  have hF : (F.card : ℤ) = 7 - dev A a - dev A b - deficit A a b := by
    dsimp [F]
    rw [card_blueCommon h, blue_common_on_pair h a b hab_ne, hab, red_common h a b hab]
    unfold dev
    omega
  have hpc_disjoint : Disjoint P C := by
    apply Finset.disjoint_left.mpr
    intro k hk hkC
    rcases (show k = a ∨ k = b by simpa [P] using hk) with rfl | rfl
    · simp [C, h.loopless] at hkC
    · simp [C, h.loopless] at hkC
  have hf_disjoint : Disjoint (P ∪ C) F := by
    apply Finset.disjoint_left.mpr
    intro k hk hkF
    rcases Finset.mem_union.mp hk with hkP | hkC
    · rcases (show k = a ∨ k = b by simpa [P] using hkP) with rfl | rfl
      · simp [F] at hkF
      · simp [F] at hkF
    · have hred := (mem_redCommon.mp hkC).1
      have hblue := (mem_blueCommon.mp hkF).1.2
      omega
  have hP_near (c : V) (hc : c ∈ C) : P ⊆ redNeighbors A c := by
    obtain ⟨hac, hbc⟩ := mem_redCommon.mp hc
    intro k hk
    rcases (show k = a ∨ k = b by simpa [P] using hk) with hka | hkb
    · subst k
      exact mem_redNeighbors.mpr ((h.symm c a).trans hac)
    · subst k
      exact mem_redNeighbors.mpr ((h.symm c b).trans hbc)
  have triangle (c : V) (hc : c ∈ C) :
      dev A a + dev A b + dev A c + deficit A a b + deficit A a c + deficit A b c +
        ((inside c).card : ℤ) + ((blueNeighbors A c ∩ F).card : ℤ) = 0 := by
    obtain ⟨hac, hbc⟩ := mem_redCommon.mp hc
    have ht := triangle_neighborhoods h hab hac hbc
    rw [red_common h a b hab, red_common h a c hac, red_common h b c hbc] at ht
    change deg A a + deg A b + deg A c + ((inside c).card : ℤ) +
      ((blueNeighbors A c ∩ F).card : ℤ) = _ at ht
    unfold dev
    omega
  have near_card (c : V) (hc : c ∈ C) :
      ((near c).card : ℤ) = 7 + dev A c + deficit A a c + deficit A b c +
        ((inside c).card : ℤ) := by
    have hcF : c ∉ F := fun hf => (Finset.disjoint_left.mp hf_disjoint)
      (Finset.mem_union_right P hc) hf
    have hsplit : near c ∪ (blueNeighbors A c ∩ F) = F := by
      ext k
      simp only [near, Finset.mem_union, Finset.mem_inter, mem_redNeighbors, mem_blueNeighbors]
      constructor
      · rintro (⟨_, hk⟩ | ⟨_, hk⟩) <;> exact hk
      · intro hk
        have hne : c ≠ k := fun he => hcF (he ▸ hk)
        rcases h.binary c k with hzero | hone
        · exact Or.inr ⟨⟨hne, hzero⟩, hk⟩
        · exact Or.inl ⟨hone, hk⟩
    have hdis : Disjoint (near c) (blueNeighbors A c ∩ F) := by
      apply Finset.disjoint_left.mpr
      intro k hk hk'
      have he := mem_redNeighbors.mp (Finset.mem_inter.mp hk).1
      have he' := (mem_blueNeighbors.mp (Finset.mem_inter.mp hk').1).2
      omega
    have hadd := Finset.card_union_of_disjoint hdis
    rw [hsplit] at hadd
    have ht := triangle c hc
    omega
  have hP_disjoint (c d : V) : Disjoint P (near c ∩ near d) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    exact Finset.disjoint_left.mp hf_disjoint (Finset.mem_union_left C hk)
      (Finset.mem_inter.mp (Finset.mem_inter.mp hk').1).2
  have near_subset (c d : V) (hc : c ∈ C) (hd : d ∈ C) :
      P ∪ (near c ∩ near d) ⊆ redCommon A c d := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · exact Finset.mem_inter.mpr ⟨hP_near c hc hk, hP_near d hd hk⟩
    · obtain ⟨hk₁, hk₂⟩ := Finset.mem_inter.mp hk
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk₁).1, (Finset.mem_inter.mp hk₂).1⟩
  have near_inter (c d : V) :
      ((near c).card : ℤ) + ((near d).card : ℤ) - (F.card : ℤ) ≤
        ((near c ∩ near d).card : ℤ) := by
    have hu : near c ∪ near d ⊆ F := by
      intro k hk
      rcases Finset.mem_union.mp hk with hk | hk <;> exact (Finset.mem_inter.mp hk).2
    have hle := Finset.card_le_card hu
    have he := Finset.card_union_add_card_inter (near c) (near d)
    omega
  have blue_pair (c d : V) (hc : c ∈ C) (hd : d ∈ C) (hcd : c ≠ d) (hb : A c d = 0) :
      C.card = 4 ∧ F.card = 7 ∧ (inside c).card = 0 ∧ (inside d).card = 0 ∧
        ((near c).card : ℤ) = 7 + dev A c ∧ ((near d).card : ℤ) = 7 + dev A d := by
    have hcount := Finset.card_le_card (near_subset c d hc hd)
    rw [Finset.card_union_of_disjoint (hP_disjoint c d), hP] at hcount
    have hpages := card_redCommon h c d
    rw [blue_pair_red_common c d hcd hb] at hpages
    have hinter := near_inter c d
    have hf_c := near_card c hc
    have hf_d := near_card d hd
    have hdab := deficit_nonnegative h a b
    have hdac := deficit_nonnegative h a c
    have hdbc := deficit_nonnegative h b c
    have hdad := deficit_nonnegative h a d
    have hdbd := deficit_nonnegative h b d
    have hdcd := deficit_nonnegative h c d
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have blue_of_empty_inside (v w : V) (hw : w ∈ C) (hv0 : (inside v).card = 0) :
      A v w = 0 := by
    rcases h.binary v w with hz | ho
    · exact hz
    · have hmem : w ∈ inside v := Finset.mem_inter.mpr ⟨mem_redNeighbors.mpr ho, hw⟩
      rw [Finset.card_eq_zero.mp hv0] at hmem
      exact (Finset.notMem_empty _ hmem).elim
  have clique (c d : V) (hc : c ∈ C) (hd : d ∈ C) (hcd : c ≠ d) : A c d = 1 := by
    rcases h.binary c d with hb | hr
    · exfalso
      obtain ⟨hC4, hF7, hc0, _, hfc, _⟩ := blue_pair c d hc hd hcd hb
      have hindep (v : V) (hv : v ∈ C) :
          (inside v).card = 0 ∧ ((near v).card : ℤ) = 7 + dev A v := by
        by_cases he : v = c
        · subst v
          exact ⟨hc0, hfc⟩
        · have hz := blue_of_empty_inside c v hv hc0
          obtain ⟨_, _, _, hv0, _, hfv⟩ := blue_pair c v hc hv (Ne.symm he) hz
          exact ⟨hv0, hfv⟩
      have hOccupied : (P ∪ C ∪ F).card = 13 := by
        rw [Finset.card_union_of_disjoint hf_disjoint, Finset.card_union_of_disjoint hpc_disjoint,
          hP, hC4, hF7]
      have hout (v : V) (hv : v ∈ C) : (outside v).card = 6 := by
        obtain ⟨hv0, hfv⟩ := hindep v hv
        have hinter : redNeighbors A v ∩ (P ∪ C ∪ F) = P ∪ near v := by
          ext k
          simp only [Finset.mem_inter, Finset.mem_union, near]
          constructor
          · rintro ⟨hk, (hkP | hkC) | hkF⟩
            · exact Or.inl hkP
            · have hkv : k ∈ inside v := Finset.mem_inter.mpr ⟨hk, hkC⟩
              rw [Finset.card_eq_zero.mp hv0] at hkv
              exact False.elim (Finset.notMem_empty _ hkv)
            · exact Or.inr ⟨hk, hkF⟩
          · rintro (hkP | ⟨hk, hkF⟩)
            · exact ⟨hP_near v hv hkP, Or.inl (Or.inl hkP)⟩
            · exact ⟨hk, Or.inr hkF⟩
        have hdis : Disjoint P (near v) := by
          apply Finset.disjoint_left.mpr
          intro k hk hkn
          exact Finset.disjoint_left.mp hf_disjoint (Finset.mem_union_left C hk)
            (Finset.mem_inter.mp hkn).2
        have he := Finset.card_sdiff_add_card_inter (redNeighbors A v) (P ∪ C ∪ F)
        rw [hinter, Finset.card_union_of_disjoint hdis, hP] at he
        change (outside v).card + (2 + (near v).card) = (redNeighbors A v).card at he
        have hdeg := card_redNeighbors h v
        unfold dev at hfv
        omega
      have hout_disjoint : (C : Set V).PairwiseDisjoint outside := by
        intro v hv w hw hvw
        change v ∈ C at hv
        change w ∈ C at hw
        apply Finset.disjoint_left.mpr
        intro k hk₁ hk₂
        obtain ⟨hv0, hfv⟩ := hindep v hv
        obtain ⟨_, hfw⟩ := hindep w hw
        have hblue := blue_of_empty_inside v w hw hv0
        have hkR : k ∈ redCommon A v w := Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp hk₁).1, (Finset.mem_sdiff.mp hk₂).1⟩
        have hkn := (Finset.mem_sdiff.mp hk₁).2
        have hknot : k ∉ P ∪ (near v ∩ near w) := by
          intro hk
          apply hkn
          rcases Finset.mem_union.mp hk with hk | hk
          · exact Finset.mem_union_left F (Finset.mem_union_left C hk)
          · exact Finset.mem_union_right (P ∪ C)
              (Finset.mem_inter.mp (Finset.mem_inter.mp hk).1).2
        have hsub : insert k (P ∪ (near v ∩ near w)) ⊆ redCommon A v w := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hkR
          · exact near_subset v w hv hw hz
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hknot, Finset.card_union_of_disjoint (hP_disjoint v w),
          hP] at hle
        have hinter := near_inter v w
        have hpages := card_redCommon h v w
        rw [blue_pair_red_common v w hvw hblue] at hpages
        have hdef := deficit_nonnegative h v w
        omega
      have hsub : C.biUnion outside ⊆ Finset.univ \ (P ∪ C ∪ F) := by
        intro k hk
        obtain ⟨v, _, hkv⟩ := Finset.mem_biUnion.mp hk
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hkv).2⟩
      have hsmall := Finset.card_le_card hsub
      rw [Finset.card_biUnion hout_disjoint,
        Finset.sum_const_nat (fun v hv => hout v hv)] at hsmall
      have hrest := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P ∪ C ∪ F))
      rw [hOccupied, Finset.card_univ, Fintype.card_fin] at hrest
      omega
    · exact hr
  refine ⟨fun c d hac hbc had hbd =>
    clique c d (mem_redCommon.mpr ⟨hac, hbc⟩) (mem_redCommon.mpr ⟨had, hbd⟩), ?_⟩
  intro c hac hbc
  have hc : c ∈ C := mem_redCommon.mpr ⟨hac, hbc⟩
  have hInside : inside c = C.erase c := by
    ext k
    simp only [inside, Finset.mem_inter, mem_redNeighbors, Finset.mem_erase]
    exact ⟨fun ⟨hck, hk⟩ => ⟨(red_ne h hck).symm, hk⟩,
      fun ⟨hne, hk⟩ => ⟨clique c k hc hk hne.symm, hk⟩⟩
  have hInsideCard := Finset.card_erase_add_one hc
  rw [← hInside] at hInsideCard
  have ht := triangle c hc
  have hdac := deficit_nonnegative h a c
  have hdbc := deficit_nonnegative h b c
  omega

/-- Four pages on a red edge between degree-fifteen vertices already
contribute at least thirty-six to the variation. -/
theorem no_saturated_zero_pair {A : V → V → ℤ} (h : Avoiding A) {i j : V}
    (di : dev A i = 0) (dj : dev A j = 0) (e : A i j = 1)
    (sat : common A i j = 4) : 36 ≤ variation A := by
  have hC := card_redCommon h i j
  rw [sat] at hC
  have hb := (common_red_clique h e (by omega)).2
  have hpage (k : V) (hk : k ∈ redCommon A i j) : 9 ≤ (dev A k) ^ 2 := by
    obtain ⟨he₁, he₂⟩ := mem_redCommon.mp hk
    have hd : dev A k ≤ -3 := by simpa [di, dj] using hb k he₁ he₂
    have hp := mul_nonneg (show 0 ≤ -dev A k - 3 by omega)
      (show 0 ≤ -dev A k + 3 by omega)
    nlinarith only [hp]
  calc
    36 = ∑ k ∈ redCommon A i j, (9 : ℤ) := by
      simp [Finset.sum_const, hC]
    _ ≤ ∑ k ∈ redCommon A i j, (dev A k) ^ 2 := Finset.sum_le_sum hpage
    _ ≤ variation A := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro k _ _
      exact sq_nonneg (dev A k))

end LeapsInBounds.Proofs.BookRamsey511

namespace LeapsInBounds.Proofs.BookRamsey511

open scoped BigOperators

private def ones : Matrix (Fin 33) (Fin 33) ℤ := Matrix.of fun _ _ => 1

/-- Center the adjacency matrix and reduce modulo a prime dividing the resulting
square. Nilpotence then forces its trace to vanish in that field. -/
private theorem regular_matrix_impossible (p : ℕ) [Fact (Nat.Prime p)]
    (A : Matrix (Fin 33) (Fin 33) ℤ) (d μ b : ℤ)
    (hdiag : ∀ i, A i i = 0)
    (hrow : ∀ i, ∑ j, A i j = d) (hcol : ∀ j, ∑ i, A i j = d)
    (hsq : A * A = (d - μ) • 1 - b • A + μ • ones)
    (hzI : ((33 ^ 2 * (4 * (d - μ) + b ^ 2) : ℤ) : ZMod p) = 0)
    (hzJ : ((33 ^ 2 * 4 * μ - 33 * (2 * d + b) ^ 2 : ℤ) : ZMod p) = 0)
    (htrace : ((33 * (33 * b - (2 * d + b)) : ℤ) : ZMod p) ≠ 0) : False := by
  have hAJ : A * ones = d • ones := by
    ext i j
    simp [ones, Matrix.mul_apply, Matrix.smul_apply, hrow]
  have hJA : ones * A = d • ones := by
    ext i j
    simp [ones, Matrix.mul_apply, Matrix.smul_apply, hcol]
  have hJJ : ones * ones = (33 : ℤ) • ones := by
    ext i j
    simp [ones, Matrix.mul_apply, Matrix.smul_apply]
  let M := (66 : ℤ) • A + (33 * b) • (1 : Matrix (Fin 33) (Fin 33) ℤ) - (2 * d + b) • ones
  have hM (i j : Fin 33) :
      (M * M) i j = (33 ^ 2 * (4 * (d - μ) + b ^ 2)) * (1 : Matrix _ _ ℤ) i j +
        (33 ^ 2 * 4 * μ - 33 * (2 * d + b) ^ 2) := by
    simp only [M, sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, hsq, hAJ, hJA, hJJ, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    simp only [ones, Matrix.of_apply]
    ring
  let N := M.map (Int.castRingHom (ZMod p))
  have hnil : IsNilpotent N := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    change (M.map _) * (M.map _) = _
    rw [← Matrix.map_mul]
    ext i j
    change (((M * M) i j : ℤ) : ZMod p) = 0
    rw [hM, Int.cast_add, Int.cast_mul, hzI, hzJ, zero_mul, zero_add]
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have hMdiag (i : Fin 33) : M i i = 33 * b - (2 * d + b) := by
    simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, hdiag, ones, Matrix.of_apply, mul_zero, zero_add, mul_one]
  have hNtrace : N.trace = ((33 * (33 * b - (2 * d + b)) : ℤ) : ZMod p) := by
    change (∑ i, ((M i i : ℤ) : ZMod p)) = _
    simp only [hMdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat]
  exact htrace (hNtrace.symm.trans ht)

private theorem saturated_regular_square {A : V → V → ℤ}
    (h : Avoiding A) (d : ℤ) (hd : ∀ i, deg A i = d) (hq : variation A = 33) :
    let M : Matrix V V ℤ := Matrix.of A
    M * M = (d - (2 * d - 21)) • 1 - (2 * d - 25) • M + (2 * d - 21) • ones := by
  intro M
  ext i j
  change common A i j = ((d - (2 * d - 21)) • (1 : Matrix V V ℤ) -
    (2 * d - 25) • Matrix.of A + (2 * d - 21) • ones) i j
  have hzero := clean_deficit_zero h i (clean_of_variation_eq h hq i) j
  unfold deficit at hzero
  simp only [hd] at hzero
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.of_apply, ones]
  by_cases hij : i = j
  · subst j
    simp [h.loopless] at hzero ⊢
    omega
  · simp [hij] at hzero ⊢
    linear_combination -hzero

private theorem no_saturated_regular {A : V → V → ℤ} (h : Avoiding A)
    (p : ℕ) [Fact (Nat.Prime p)] (d : ℤ) (hd : ∀ i, deg A i = d) (hq : variation A = 33)
    (hzI : ((33 ^ 2 * (4 * (d - (2 * d - 21)) + (2 * d - 25) ^ 2) : ℤ) : ZMod p) = 0)
    (hzJ : ((33 ^ 2 * 4 * (2 * d - 21) - 33 * (2 * d + (2 * d - 25)) ^ 2 : ℤ) : ZMod p) = 0)
    (htrace : ((33 * (33 * (2 * d - 25) - (2 * d + (2 * d - 25))) : ℤ) : ZMod p) ≠ 0) : False := by
  let M : Matrix V V ℤ := Matrix.of A
  have hcol (j : V) : (∑ i, M i j) = d := by
    calc
      (∑ i, M i j) = ∑ i, M j i := Finset.sum_congr rfl (fun i _ => h.symm i j)
      _ = d := hd j
  exact regular_matrix_impossible p M d (2 * d - 21) (2 * d - 25) h.loopless hd hcol
    (saturated_regular_square h d hd hq) hzI hzJ htrace

/-- Saturation at degree 14 is impossible modulo 37. -/
theorem Avoiding.false_of_dev_all_neg_one {A : V → V → ℤ} (h : Avoiding A)
    (hdev : ∀ i, dev A i = -1) : False := by
  have hd (i : V) : deg A i = 14 := by
    have hi := hdev i
    unfold dev at hi
    omega
  have hq : variation A = 33 := by norm_num [variation, hdev]
  exact @no_saturated_regular A h 37 ⟨by decide⟩ 14 hd hq (by decide) (by decide) (by decide)

/-- Saturation at degree 16 is impossible modulo 23. -/
theorem Avoiding.false_of_dev_all_pos_one {A : V → V → ℤ} (h : Avoiding A)
    (hdev : ∀ i, dev A i = 1) : False := by
  have hd (i : V) : deg A i = 16 := by
    have hi := hdev i
    unfold dev at hi
    omega
  have hq : variation A = 33 := by norm_num [variation, hdev]
  exact @no_saturated_regular A h 23 ⟨by decide⟩ 16 hd hq (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.BookRamsey511

namespace LeapsInBounds.Proofs.BookRamsey511

open scoped BigOperators

variable {A : V → V → ℤ}

private theorem one_le_sq_of_ne_zero (x : ℤ) (hn : x ≠ 0) : 1 ≤ x ^ 2 := by
  rcases lt_or_gt_of_ne hn with hl | hr
  · have := sq_ge_neg x
    omega
  · have := sq_ge_self x
    omega

private theorem ordinary_not_clean (h : Avoiding A) (i : V) (hi : dev A i = 0) :
    rowDeficit A i ≠ 0 := by
  intro hz
  have d : deg A i = 15 := by unfold dev at hi; omega
  have other (j : V) (he : A i j = 1) : dev A j ≠ 0 := by
    intro hj
    have hs := red_common h i j he
    rw [clean_deficit_zero h i hz j] at hs
    have := no_saturated_zero_pair h hi hj he (by omega)
    have := variation_le h
    omega
  have q : deg A i ≤ variation A := by
    apply Finset.sum_le_sum
    intro j _
    rcases h.binary i j with he | he
    · rw [he]
      exact sq_nonneg _
    · rw [he]
      exact one_le_sq_of_ne_zero _ (other j he)
  have b : 4 * deg A i ≤ ∑ j, rowDeficit A j := by
    unfold deg
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rcases h.binary i j with he | he
    · simpa [he] using row_deficit_nonnegative h j
    · simpa [he] using clean_red_zero_dev_requires_four h hz he (Or.inl ⟨hi, other j he⟩)
  rw [global_deficit_sum h.symm] at b
  omega

private theorem ordinary_cost_four (h : Avoiding A) (hq : 23 ≤ variation A)
    (i : V) (hi : dev A i = 0) : 4 ≤ rowDeficit A i := by
  by_contra! hlt
  have ⟨z, hz⟩ := row_deficit_even h i
  have hn := row_deficit_ge_two h i (ordinary_not_clean h i hi)
  have htwo : rowDeficit A i = 2 := by omega
  have d : deg A i = 15 := by unfold dev at hi; omega
  have dirty (j : V) (he : A i j = 1) : rowDeficit A j ≠ 0 := by
    intro hc
    have hd : dev A j ≠ 0 := fun hj => ordinary_not_clean h j hj hc
    have he' : A j i = 1 := (h.symm j i).trans he
    have := clean_red_zero_dev_requires_four h hc he' (Or.inr ⟨hi, hd⟩)
    omega
  have b : (∑ j : V, (2 * A i j + (if j = i then (2 : ℤ) else 0))) ≤
      ∑ j, rowDeficit A j := by
    apply Finset.sum_le_sum
    intro j _
    by_cases heq : j = i
    · subst j
      simp [h.loopless, htwo]
    · simp only [heq, ↓reduceIte, add_zero]
      rcases h.binary i j with he | he
      · simpa [he] using row_deficit_nonnegative h j
      · simpa [he] using row_deficit_ge_two h j (dirty j he)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, global_deficit_sum h.symm] at b
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at b
  change 2 * deg A i + 2 ≤ 3 * (33 - variation A) at b
  omega

private theorem variation_small (h : Avoiding A) : variation A ≤ 21 := by
  by_contra! hb
  have odd := variation_odd h
  have hq : 23 ≤ variation A := by omega
  have term (i : V) : 4 ≤ rowDeficit A i + 4 * (dev A i)^2 := by
    by_cases hz : dev A i = 0
    · simpa [hz] using ordinary_cost_four h hq i hz
    · have := one_le_sq_of_ne_zero _ hz
      have := row_deficit_nonnegative h i
      omega
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, global_deficit_sum h.symm] at b
  change (∑ _ : V, (4 : ℤ)) ≤ 3 * (33 - variation A) + 4 * variation A at b
  norm_num at b
  have q33 : variation A = 33 := by have := variation_le h; omega
  have hc := clean_of_variation_eq h q33
  have nz (i : V) : dev A i ≠ 0 := fun hi => ordinary_not_clean h i hi (hc i)
  have unit (i : V) : dev A i = 1 ∨ dev A i = -1 := by
    have total : (∑ j, ((dev A j)^2 - 1)) = 0 := by
      rw [Finset.sum_sub_distrib]
      change variation A - (∑ _ : V, (1 : ℤ)) = 0
      norm_num [q33]
    have leTotal : (dev A i)^2 - 1 ≤ ∑ j, ((dev A j)^2 - 1) :=
      Finset.single_le_sum (fun j _ => sub_nonneg.mpr (one_le_sq_of_ne_zero _ (nz j)))
        (Finset.mem_univ i)
    have hs : (dev A i)^2 ≤ 1 := by omega
    have hn := nz i
    have aux (x : ℤ) (hx : x^2 ≤ 1) (hnx : x ≠ 0) : x = 1 ∨ x = -1 := by
      have hlo : -1 ≤ x := by nlinarith [sq_nonneg (x + 1)]
      have hhi : x ≤ 1 := by nlinarith [sq_nonneg (x - 1)]
      omega
    exact aux _ hs hn
  by_cases anypos : ∃ i, dev A i = 1
  · obtain ⟨i, hi⟩ := anypos
    apply h.false_of_dev_all_pos_one
    intro j
    exact (unit j).resolve_right (fun hj => no_clean_opposite_one h (hc i) (hc j) hi hj)
  · apply h.false_of_dev_all_neg_one
    intro i
    exact (unit i).resolve_left (fun hp => anypos ⟨i, hp⟩)

private def tri (A : V → V → ℤ) (i j k : V) : ℤ :=
  A i j * A j k * A k i

private def wt (A : V → V → ℤ) (i : V) : ℤ := max 0 (-dev A i)

private theorem tri_swap (h : Avoiding A) (i j k : V) :
    tri A i j k = tri A j i k := by
  unfold tri
  rw [h.symm i j, h.symm j k, h.symm k i]
  ring

private theorem tri_last (h : Avoiding A) (i j k : V) :
    tri A i j k = tri A i k j := by
  unfold tri
  rw [h.symm i j, h.symm j k, h.symm k i]
  ring

private theorem tri_row (h : Avoiding A) (i j : V) :
    (∑ k, tri A i j k) = A i j * common A i j := by
  unfold tri common
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.symm j k, h.symm k i]
  ring

private theorem weighted_upper (h : Avoiding A) (i : V) :
    wt A i * (∑ j, ∑ k, tri A i j k) ≤ 56 * (dev A i)^2 := by
  have d : (∑ j, ∑ k, tri A i j k) ≤ 4 * deg A i := by
    unfold deg
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [tri_row h]
    rcases h.binary i j with he | he
    · simp [he]
    · simpa [he] using h.red_cap i j he
  have w := mul_le_mul_of_nonneg_left d (le_max_left 0 (-dev A i))
  change wt A i * _ ≤ _ at w
  apply w.trans
  have hd : deg A i = 15 + dev A i := by unfold dev; ring
  rw [hd]
  have aux (x : ℤ) (lo : -4 ≤ x) (hi : x ≤ 3) :
      max 0 (-x) * (4 * (15 + x)) ≤ 56 * x^2 := by
    interval_cases x <;> norm_num
  exact aux _ (dev_range h i).1 (dev_range h i).2

private def tripleSum (f : V → V → V → ℤ) := ∑ i, ∑ j, ∑ k, f i j k

private theorem triple_first_second (f : V → V → V → ℤ) :
    tripleSum (fun i j k => f j i k) = tripleSum f := by
  unfold tripleSum
  rw [Finset.sum_comm]

private theorem triple_second_third (f : V → V → V → ℤ) :
    tripleSum (fun i j k => f i k j) = tripleSum f := by
  unfold tripleSum
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

private theorem weighted_triangle_sum (h : Avoiding A)
    (hw : ∀ i j k, A i j = 1 → A j k = 1 → A k i = 1 →
      2 ≤ wt A i + wt A j + wt A k) :
    2 * tripleSum (tri A) ≤ 168 * variation A := by
  let f : V → V → V → ℤ := fun i j k => wt A i * tri A i j k
  let g : V → V → V → ℤ := fun i j k => wt A j * tri A i j k
  let t : V → V → V → ℤ := fun i j k => wt A k * tri A i j k
  have eqg : tripleSum g = tripleSum f := by
    refine (congrArg tripleSum (show g = (fun i j k => f j i k) from ?_)).trans
      (triple_first_second f)
    funext i j k
    dsimp [g, f]
    rw [tri_swap h i j k]
  have eqt : tripleSum t = tripleSum g := by
    refine (congrArg tripleSum (show t = (fun i j k => g i k j) from ?_)).trans
      (triple_second_third g)
    funext i j k
    dsimp [g, t]
    rw [tri_last h i j k]
  have point (i j k : V) : 2 * tri A i j k ≤ f i j k + g i j k + t i j k := by
    dsimp [f, g, t, tri]
    rcases h.binary i j with ha | ha <;> rcases h.binary j k with hb | hb <;>
      rcases h.binary k i with hc | hc <;> simp [ha, hb, hc]
    exact hw i j k ha hb hc
  have combined : 2 * tripleSum (tri A) ≤ tripleSum f + tripleSum g + tripleSum t := by
    simp only [tripleSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      Finset.sum_le_sum (fun k _ => point i j k)))
  have upper : tripleSum f ≤ 56 * variation A := by
    unfold tripleSum variation
    dsimp [f]
    simp only [← Finset.mul_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => weighted_upper h i)
  rw [eqt, eqg] at combined
  omega

private theorem triangle_lower (h : Avoiding A) :
    1881 - variation A ≤ tripleSum (tri A) := by
  have point (i j : V) : 4 * A i j - deficit A i j ≤ ∑ k, tri A i j k := by
    rw [tri_row h]
    rcases h.binary i j with he | he
    · simpa [he] using deficit_nonnegative h i j
    · simp [he, red_common h i j he]
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => point i j))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at b
  change 4 * (∑ i, deg A i) - (∑ i, rowDeficit A i) ≤ tripleSum (tri A) at b
  rw [global_deficit_sum h.symm] at b
  have := dev_sum_eq A
  have := devSum_ge_neg_variation A
  omega

private theorem triangle_weight (h : Avoiding A) (i j k : V)
    (a : A i j = 1) (b : A j k = 1) (c : A k i = 1) :
    2 ≤ wt A i + wt A j + wt A k := by
  have a' : A j i = 1 := (h.symm j i).trans a
  have b' : A k j = 1 := (h.symm k j).trans b
  have c' : A i k = 1 := (h.symm i k).trans c
  unfold wt
  have wi := le_max_right (0 : ℤ) (-dev A i)
  have wj := le_max_right (0 : ℤ) (-dev A j)
  have wk := le_max_right (0 : ℤ) (-dev A k)
  have fi := le_max_left (0 : ℤ) (-dev A i)
  have fj := le_max_left (0 : ℤ) (-dev A j)
  have fk := le_max_left (0 : ℤ) (-dev A k)
  by_cases di : 0 ≤ dev A i <;> by_cases dj : 0 ≤ dev A j <;> by_cases dk : 0 ≤ dev A k
  all_goals first
    | have := (common_red_clique h a (by omega)).2 k c' b; omega
    | have := (common_red_clique h b (by omega)).2 i a' c; omega
    | have := (common_red_clique h c (by omega)).2 j b' a; omega
    | omega

/-- Every red-blue coloring of the complete graph on 33 vertices contains
a red five-page book or a blue eleven-page book. -/
theorem book_ramsey_5_11_upper : LeapsInBounds.BookRamsey.UpperBound 5 11 33 := by
  apply upperBound_of_no_avoiding
  intro A h
  have := variation_small h
  have := weighted_triangle_sum h (triangle_weight h)
  have := triangle_lower h
  omega

end LeapsInBounds.Proofs.BookRamsey511
