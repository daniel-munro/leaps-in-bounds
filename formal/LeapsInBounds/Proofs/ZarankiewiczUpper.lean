module

public import LeapsInBounds.Statements.Zarankiewicz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
  # Upper Bounds for Zarankiewicz Numbers (`ZarankiewiczUpper`)

  Pure-kernel Lean 4 formalizations of upper bounds on diagonal Zarankiewicz
  numbers `z(n; t) = Z(n, n, t, t)`:

  1. **Roman (1975) rectangular convexity bound** via double-counting `t`-row stars
     and the discrete tangent inequality for `Nat.choose · t`.
  2. **Iterated row-deletion averaging** (`m × n → (m + 1) × n`) extending sharp
     rectangular Roman bounds to larger square matrices.
  3. **Closed-form zero-counting pigeonhole bounds** for `t ≤ n ≤ 2t - 1`
     (`n² - 2n + 2t - 1`) and `n = 2t` (`4t² - 3t - 1`).

  All proofs run purely inside the Lean 4 kernel (no `native_decide`, no `sorryAx`)
  and depend only on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace LeapsInBounds.Proofs.ZarankiewiczUpper

open LeapsInBounds.Zarankiewicz

/-! ## Rectangular Matrix Definitions and Incidence Sums -/

private def HasAllOnesRect {m n : ℕ} (t : ℕ) (M : Fin m → Fin n → Bool) : Prop :=
  ∃ rows : Finset (Fin m), ∃ cols : Finset (Fin n),
    rows.card = t ∧ cols.card = t ∧ ∀ r ∈ rows, ∀ c ∈ cols, M r c = true

private def onesRect {m n : ℕ} (M : Fin m → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n => M p.1 p.2 = true).card

private def UpperBoundRect (m n t k : ℕ) : Prop :=
  ∀ M : Fin m → Fin n → Bool, ¬ HasAllOnesRect t M → onesRect M ≤ k

private theorem upperBound_of_rect {n t k : ℕ} (h : UpperBoundRect n n t k) :
    UpperBound n t k := by
  intro M hfree
  exact h M hfree

private def colDeg {m n : ℕ} (M : Fin m → Fin n → Bool) (c : Fin n) : ℕ :=
  (Finset.univ.filter fun r : Fin m => M r c = true).card

private def rowDeg {m n : ℕ} (M : Fin m → Fin n → Bool) (r : Fin m) : ℕ :=
  (Finset.univ.filter fun c : Fin n => M r c = true).card

private def rowZeros {m n : ℕ} (M : Fin m → Fin n → Bool) (r : Fin m) : ℕ :=
  (Finset.univ.filter fun c : Fin n => M r c = false).card

private theorem sum_colDeg_eq_onesRect {m n : ℕ} (M : Fin m → Fin n → Bool) :
    ∑ c : Fin n, colDeg M c = onesRect M := by
  unfold colDeg onesRect
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem sum_rowDeg_eq_onesRect {m n : ℕ} (M : Fin m → Fin n → Bool) :
    ∑ r : Fin m, rowDeg M r = onesRect M := by
  unfold rowDeg onesRect
  simp only [Finset.card_filter, Fintype.sum_prod_type]

private theorem rowDeg_add_rowZeros {m n : ℕ} (M : Fin m → Fin n → Bool) (r : Fin m) :
    rowDeg M r + rowZeros M r = n := by
  unfold rowDeg rowZeros
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ c : Fin n,
      (if M r c = true then 1 else 0) + (if M r c = false then 1 else 0) = 1 := by
    intro c
    cases M r c <;> simp
  simp [h1]

private theorem onesRect_add_sum_rowZeros {m n : ℕ} (M : Fin m → Fin n → Bool) :
    onesRect M + ∑ r : Fin m, rowZeros M r = m * n := by
  rw [← sum_rowDeg_eq_onesRect M, ← Finset.sum_add_distrib]
  simp [rowDeg_add_rowZeros]

/-! ## Roman (1975) Convexity Inequality and Rectangular Upper Bound -/

private theorem mul_choose_succ : ∀ k u : ℕ,
    (u + 1) * Nat.choose (k + 1) (u + 1) = (k + 1) * Nat.choose k u
  | 0, 0 => by simp
  | 0, u + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.mul_zero,
      Nat.mul_zero]
  | k + 1, 0 => by simp [Nat.choose_one_right]
  | k + 1, u + 1 => by
    have ih1 := mul_choose_succ k (u + 1)
    have ih2 := mul_choose_succ k u
    have hpas : Nat.choose (k + 1) (u + 1) = Nat.choose k u + Nat.choose k (u + 1) := by
      have h := Nat.choose_succ_succ k u
      simp only [Nat.succ_eq_add_one] at h
      omega
    calc (u + 1 + 1) * Nat.choose (k + 1 + 1) (u + 1 + 1)
        = (u + 1 + 1) * (Nat.choose (k + 1) (u + 1) + Nat.choose (k + 1) (u + 1 + 1)) := by
            rw [Nat.choose_succ_succ]
      _ = (u + 1) * Nat.choose (k + 1) (u + 1) + Nat.choose (k + 1) (u + 1) +
            (u + 1 + 1) * Nat.choose (k + 1) (u + 1 + 1) := by
            rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      _ = (k + 1) * Nat.choose k u + Nat.choose (k + 1) (u + 1) +
            (k + 1) * Nat.choose k (u + 1) := by rw [ih2, ih1]
      _ = (k + 1) * (Nat.choose k u + Nat.choose k (u + 1)) + Nat.choose (k + 1) (u + 1) := by
            rw [Nat.mul_add]; ac_rfl
      _ = (k + 1) * Nat.choose (k + 1) (u + 1) + Nat.choose (k + 1) (u + 1) := by
            rw [← hpas]
      _ = (k + 1 + 1) * Nat.choose (k + 1) (u + 1) := by
            rw [Nat.add_mul (k + 1) 1, Nat.one_mul]

private theorem roman_tangent_eq (k t : ℕ) (ht : 1 ≤ t) :
    Nat.choose k (t - 1) * (k + 1) =
      Nat.choose (k + 1) t + (t - 1) * Nat.choose (k + 1) t := by
  cases t with
  | zero => omega
  | succ u =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_comm (Nat.choose k u) (k + 1), ← mul_choose_succ k u]
    rw [Nat.add_comm u 1, Nat.add_mul, Nat.one_mul]

private theorem roman_convexity_down (k t : ℕ) (ht : 1 ≤ t) :
    ∀ j ≤ k + 1,
      Nat.choose k (t - 1) * (k + 1 - j) ≤
        Nat.choose (k + 1 - j) t + (t - 1) * Nat.choose (k + 1) t
  | 0, _ => by simp [roman_tangent_eq k t ht]
  | j + 1, hj => by
    have ih := roman_convexity_down k t ht j (by omega)
    rw [show k + 1 - (j + 1) = k - j by omega]
    rw [show k + 1 - j = (k - j) + 1 by omega] at ih
    cases t with
    | zero => omega
    | succ u =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Nat.mul_add, Nat.mul_one] at ih
      have hpas : Nat.choose ((k - j) + 1) (u + 1) =
          Nat.choose (k - j) u + Nat.choose (k - j) (u + 1) := by
        have h := Nat.choose_succ_succ (k - j) u
        simp only [Nat.succ_eq_add_one] at h
        omega
      rw [hpas] at ih
      have hle : Nat.choose (k - j) u ≤ Nat.choose k u :=
        Nat.choose_le_choose u (by omega)
      omega

private theorem roman_convexity_up (k t : ℕ) (ht : 1 ≤ t) :
    ∀ j : ℕ,
      Nat.choose k (t - 1) * (k + 1 + j) ≤
        Nat.choose (k + 1 + j) t + (t - 1) * Nat.choose (k + 1) t
  | 0 => by simp [roman_tangent_eq k t ht]
  | j + 1 => by
    have ih := roman_convexity_up k t ht j
    cases t with
    | zero => omega
    | succ u =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega]
      have hpas : Nat.choose ((k + 1 + j) + 1) (u + 1) =
          Nat.choose (k + 1 + j) u + Nat.choose (k + 1 + j) (u + 1) := by
        have h := Nat.choose_succ_succ (k + 1 + j) u
        simp only [Nat.succ_eq_add_one] at h
        omega
      rw [Nat.mul_add, Nat.mul_one, hpas]
      have hle : Nat.choose k u ≤ Nat.choose (k + 1 + j) u :=
        Nat.choose_le_choose u (by omega)
      omega

private theorem roman_convexity (k t d : ℕ) (ht : 1 ≤ t) :
    Nat.choose k (t - 1) * d ≤ Nat.choose d t + (t - 1) * Nat.choose (k + 1) t := by
  by_cases hd : d ≤ k + 1
  · have h := roman_convexity_down k t ht (k + 1 - d) (by omega)
    rwa [show k + 1 - (k + 1 - d) = d by omega] at h
  · have h := roman_convexity_up k t ht (d - (k + 1))
    rwa [show k + 1 + (d - (k + 1)) = d by omega] at h

private def romanFormula (m n t k : ℕ) : ℕ :=
  ((t - 1) * Nat.choose m t + n * ((t - 1) * Nat.choose (k + 1) t)) / Nat.choose k (t - 1)

private theorem upperBoundRect_roman (m n t k : ℕ) (ht : 1 ≤ t) (hk : t - 1 ≤ k) :
    UpperBoundRect m n t (romanFormula m n t k) := by
  intro M hfree
  let T : Finset (Finset (Fin m)) := Finset.univ.powersetCard t
  have hcol_le : ∀ rows ∈ T,
      (Finset.univ.filter fun c : Fin n => ∀ r ∈ rows, M r c = true).card ≤ t - 1 := by
    intro rows hrows
    have hrc : rows.card = t := (Finset.mem_powersetCard.mp hrows).2
    by_contra hlt
    have hge : t ≤ (Finset.univ.filter fun c : Fin n => ∀ r ∈ rows, M r c = true).card := by
      omega
    obtain ⟨cols, hsub, hcc⟩ := Finset.exists_subset_card_eq hge
    refine hfree ⟨rows, cols, hrc, hcc, fun r hr c hc => ?_⟩
    exact (Finset.mem_filter.mp (hsub hc)).2 r hr
  have hstars : ∑ c : Fin n, Nat.choose (colDeg M c) t ≤ (t - 1) * Nat.choose m t := by
    have hswap :
        ∑ rows ∈ T, ∑ c : Fin n, (if ∀ r ∈ rows, M r c = true then 1 else 0) =
          ∑ c : Fin n, ∑ rows ∈ T, (if ∀ r ∈ rows, M r c = true then 1 else 0) :=
      Finset.sum_comm
    have hlhs :
        ∑ rows ∈ T, ∑ c : Fin n, (if ∀ r ∈ rows, M r c = true then 1 else 0) ≤
          (t - 1) * Nat.choose m t := by
      calc ∑ rows ∈ T, ∑ c : Fin n, (if ∀ r ∈ rows, M r c = true then 1 else 0)
          = ∑ rows ∈ T, (Finset.univ.filter fun c : Fin n => ∀ r ∈ rows, M r c = true).card := by
              refine Finset.sum_congr rfl fun rows _ => ?_
              rw [Finset.card_filter]
        _ ≤ ∑ _rows ∈ T, (t - 1) := Finset.sum_le_sum fun rows hrows => hcol_le rows hrows
        _ = T.card * (t - 1) := by simp
        _ = (t - 1) * Nat.choose m t := by
              simp only [T, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
              exact Nat.mul_comm _ _
    have hrhs :
        ∑ c : Fin n, ∑ rows ∈ T, (if ∀ r ∈ rows, M r c = true then 1 else 0) =
          ∑ c : Fin n, Nat.choose (colDeg M c) t := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.card_filter]
      have hset :
          T.filter (fun rows => ∀ r ∈ rows, M r c = true) =
            (Finset.univ.filter fun r : Fin m => M r c = true).powersetCard t := by
        ext rows
        simp only [T, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨_, hcard⟩, hM⟩ =>
            ⟨fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, hM r hr⟩, hcard⟩,
          fun ⟨hsub, hcard⟩ =>
            ⟨⟨Finset.subset_univ _, hcard⟩, fun r hr => (Finset.mem_filter.mp (hsub hr)).2⟩⟩
      rw [hset, Finset.card_powersetCard]
      rfl
    rw [← hrhs, ← hswap]
    exact hlhs
  have hconv :
      Nat.choose k (t - 1) * onesRect M ≤
        (t - 1) * Nat.choose m t + n * ((t - 1) * Nat.choose (k + 1) t) := by
    calc Nat.choose k (t - 1) * onesRect M
        = Nat.choose k (t - 1) * ∑ c : Fin n, colDeg M c := by
            rw [sum_colDeg_eq_onesRect]
      _ = ∑ c : Fin n, Nat.choose k (t - 1) * colDeg M c := Finset.mul_sum _ _ _
      _ ≤ ∑ c : Fin n, (Nat.choose (colDeg M c) t + (t - 1) * Nat.choose (k + 1) t) :=
            Finset.sum_le_sum fun c _ => roman_convexity k t (colDeg M c) ht
      _ = (∑ c : Fin n, Nat.choose (colDeg M c) t) +
            ∑ _c : Fin n, (t - 1) * Nat.choose (k + 1) t := Finset.sum_add_distrib
      _ = (∑ c : Fin n, Nat.choose (colDeg M c) t) + n * ((t - 1) * Nat.choose (k + 1) t) := by
            simp
      _ ≤ (t - 1) * Nat.choose m t + n * ((t - 1) * Nat.choose (k + 1) t) :=
            Nat.add_le_add_right hstars _
  have hpos : 0 < Nat.choose k (t - 1) := Nat.choose_pos hk
  exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hconv)

/-! ## Iterated Row-Deletion Double Counting -/

private theorem upperBoundRect_row_del {m n t u : ℕ} (hm : 1 ≤ m)
    (h : UpperBoundRect m n t u) : UpperBoundRect (m + 1) n t (((m + 1) * u) / m) := by
  intro M hfree
  have hrow : ∀ r₀ : Fin (m + 1), onesRect M ≤ rowDeg M r₀ + u := by
    intro r₀
    let M' : Fin m → Fin n → Bool := fun r c => M (r₀.succAbove r) c
    have hfree' : ¬ HasAllOnesRect t M' := by
      rintro ⟨rows, cols, hrc, hcc, hall⟩
      refine hfree ⟨rows.image r₀.succAbove, cols, ?_, hcc, ?_⟩
      · rw [Finset.card_image_of_injective _ (@Fin.succAbove_right_injective _ r₀)]
        exact hrc
      · intro r' hr' c hc
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
        exact hall r hr c hc
    have hu := h M' hfree'
    have hpart : onesRect M = rowDeg M r₀ + onesRect M' := by
      rw [← sum_rowDeg_eq_onesRect M, ← sum_rowDeg_eq_onesRect M']
      exact Fin.sum_univ_succAbove (rowDeg M) r₀
    omega
  have hsum : (m + 1) * onesRect M ≤ onesRect M + (m + 1) * u := by
    calc (m + 1) * onesRect M
        = ∑ _r₀ : Fin (m + 1), onesRect M := by simp
      _ ≤ ∑ r₀ : Fin (m + 1), (rowDeg M r₀ + u) := Finset.sum_le_sum fun r₀ _ => hrow r₀
      _ = (∑ r₀ : Fin (m + 1), rowDeg M r₀) + ∑ _r₀ : Fin (m + 1), u := Finset.sum_add_distrib
      _ = onesRect M + (m + 1) * u := by rw [sum_rowDeg_eq_onesRect]; simp
  have hmul : onesRect M * m ≤ (m + 1) * u := by
    have hstep : (m + 1) * onesRect M = m * onesRect M + onesRect M := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm (onesRect M) m]
    omega
  exact (Nat.le_div_iff_mul_le hm).mpr hmul

private def iterRowDel (m : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | s + 1, u => iterRowDel (m + 1) s (((m + 1) * u) / m)

private theorem upperBoundRect_iterRowDel : ∀ {m n t s u : ℕ}, 1 ≤ m →
    UpperBoundRect m n t u → UpperBoundRect (m + s) n t (iterRowDel m s u)
  | _, _, _, 0, _, _, h => h
  | m, n, t, s + 1, u, hm, h => by
    rw [show m + (s + 1) = (m + 1) + s by omega]
    exact upperBoundRect_iterRowDel (by omega) (upperBoundRect_row_del hm h)

/-! ## Closed-Form Zero-Counting Bounds for `n ≤ 2t` -/

private theorem card_add_sdiff {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B) :
    A.card + (B \ A).card = B.card := by
  have hdisj : Disjoint A (B \ A) :=
    Finset.disjoint_left.mpr fun _ hx hxs => (Finset.mem_sdiff.mp hxs).2 hx
  have hu := Finset.card_union_of_disjoint hdisj
  rw [Finset.union_sdiff_of_subset hAB] at hu
  exact hu.symm

private theorem hasAllOnes_of_sum_rowZeros_le {n t : ℕ} (M : Fin n → Fin n → Bool)
    (htn : t ≤ n) (rows : Finset (Fin n)) (hrc : rows.card = t)
    (hzeros : ∑ r ∈ rows, rowZeros M r ≤ n - t) : HasAllOnes t M := by
  let badCols : Finset (Fin n) :=
    rows.biUnion fun r => Finset.univ.filter fun c : Fin n => M r c = false
  have hbad : badCols.card ≤ ∑ r ∈ rows, rowZeros M r := by
    simpa [badCols, rowZeros] using
      (Finset.card_biUnion_le :
        badCols.card ≤ ∑ r ∈ rows, (Finset.univ.filter fun c : Fin n => M r c = false).card)
  let goodCols : Finset (Fin n) := Finset.univ \ badCols
  have hpart : badCols.card + goodCols.card = n := by
    simpa [Finset.card_univ, Fintype.card_fin] using card_add_sdiff (Finset.subset_univ badCols)
  have hgood : t ≤ goodCols.card := by omega
  obtain ⟨cols, hsub, hcc⟩ := Finset.exists_subset_card_eq hgood
  refine ⟨rows, cols, hrc, hcc, fun r hr c hc => ?_⟩
  have hnot : c ∉ badCols := (Finset.mem_sdiff.mp (hsub hc)).2
  by_cases hfalse : M r c = false
  · exfalso
    exact hnot (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hfalse⟩⟩)
  · cases hval : M r c
    · exact absurd hval hfalse
    · rfl

private theorem extend_subset_card {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) (hlo : A.card ≤ t) (hhi : t ≤ B.card) :
    ∃ S : Finset α, A ⊆ S ∧ S ⊆ B ∧ S.card = t := by
  have hu := card_add_sdiff hAB
  obtain ⟨T, hTB, hTc⟩ := Finset.exists_subset_card_eq (show t - A.card ≤ (B \ A).card by omega)
  have hdisj : Disjoint A T :=
    Finset.disjoint_left.mpr fun _ hx hT => (Finset.mem_sdiff.mp (hTB hT)).2 hx
  refine ⟨A ∪ T, Finset.subset_union_left,
    Finset.union_subset hAB (Finset.Subset.trans hTB Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hTc]
  omega

private theorem upperBound_le_two_t_sub_one (n t : ℕ) (ht : 1 ≤ t) (hn : t ≤ n) :
    UpperBound n t (n * n - (2 * n - 2 * t + 1)) := by
  intro M hfree
  have hones_eq : onesRect M = ones M := rfl
  have htotal := onesRect_add_sum_rowZeros M
  suffices hzeros : 2 * n - 2 * t + 1 ≤ ∑ r : Fin n, rowZeros M r by
    rw [hones_eq] at htotal
    omega
  by_contra hlt
  have hle : ∑ r : Fin n, rowZeros M r ≤ 2 * (n - t) := by omega
  let A : Finset (Fin n) := Finset.univ.filter fun r => rowZeros M r = 0
  let B : Finset (Fin n) := Finset.univ.filter fun r => rowZeros M r ≤ 1
  have hAB : A ⊆ B := by
    intro r hr
    have h0 := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩
  have hA_lt : A.card ≤ t - 1 := by
    by_contra hAge
    have htA : t ≤ A.card := by omega
    obtain ⟨rows, hrowsA, hrc⟩ := Finset.exists_subset_card_eq htA
    apply hfree
    refine hasAllOnes_of_sum_rowZeros_le M hn rows hrc ?_
    have hsum0 : ∑ r ∈ rows, rowZeros M r = 0 :=
      Finset.sum_eq_zero fun r hr => (Finset.mem_filter.mp (hrowsA hr)).2
    omega
  have hge_one : n - A.card ≤ ∑ r : Fin n, rowZeros M r := by
    have h1 : ∀ r ∈ (Finset.univ \ A), 1 ≤ rowZeros M r := by
      intro r hr
      have hne := (Finset.mem_sdiff.mp hr).2
      by_contra h0
      exact hne (Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩)
    have hsum_part : ∑ r ∈ Finset.univ \ A, rowZeros M r ≤ ∑ r : Fin n, rowZeros M r :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have hlb : (Finset.univ \ A).card ≤ ∑ r ∈ Finset.univ \ A, rowZeros M r := by
      calc (Finset.univ \ A).card
          = ∑ _r ∈ Finset.univ \ A, 1 := by simp
        _ ≤ ∑ r ∈ Finset.univ \ A, rowZeros M r := Finset.sum_le_sum h1
    have hcA : A.card + (Finset.univ \ A).card = n := by
      simpa [Finset.card_univ, Fintype.card_fin] using card_add_sdiff (Finset.subset_univ A)
    omega
  have hge_two : 2 * n - A.card - B.card ≤ ∑ r : Fin n, rowZeros M r := by
    have hs1 := Finset.sum_sdiff (Finset.subset_univ B) (f := rowZeros M)
    have hs2 := Finset.sum_sdiff hAB (f := rowZeros M)
    have hC : ∀ r ∈ Finset.univ \ B, 2 ≤ rowZeros M r := by
      intro r hr
      have hnot := (Finset.mem_sdiff.mp hr).2
      by_contra hle1
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩)
    have hBA : ∀ r ∈ B \ A, 1 ≤ rowZeros M r := by
      intro r hr
      have hnot := (Finset.mem_sdiff.mp hr).2
      by_contra h0
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩)
    have hlbC : 2 * (Finset.univ \ B).card ≤ ∑ r ∈ Finset.univ \ B, rowZeros M r := by
      calc 2 * (Finset.univ \ B).card
          = ∑ _r ∈ Finset.univ \ B, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ r ∈ Finset.univ \ B, rowZeros M r := Finset.sum_le_sum hC
    have hlbBA : (B \ A).card ≤ ∑ r ∈ B \ A, rowZeros M r := by
      calc (B \ A).card
          = ∑ _r ∈ B \ A, 1 := by simp
        _ ≤ ∑ r ∈ B \ A, rowZeros M r := Finset.sum_le_sum hBA
    have hcB : B.card + (Finset.univ \ B).card = n := by
      simpa [Finset.card_univ, Fintype.card_fin] using card_add_sdiff (Finset.subset_univ B)
    have hcBA := card_add_sdiff hAB
    omega
  have hBt : t ≤ B.card := by
    have hBn : B.card ≤ n := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ B
    omega
  obtain ⟨rows, hArows, hrowsB, hrc⟩ := extend_subset_card hAB (by omega) hBt
  have hsum_rows : ∑ r ∈ rows, rowZeros M r ≤ n - t := by
    have hs := Finset.sum_sdiff hArows (f := rowZeros M)
    have hsumA : ∑ r ∈ A, rowZeros M r = 0 :=
      Finset.sum_eq_zero fun r hr => (Finset.mem_filter.mp hr).2
    have hbound : ∑ r ∈ rows \ A, rowZeros M r ≤ (rows \ A).card := by
      calc ∑ r ∈ rows \ A, rowZeros M r
          ≤ ∑ _r ∈ rows \ A, 1 := Finset.sum_le_sum fun r hr =>
            (Finset.mem_filter.mp (hrowsB (Finset.sdiff_subset hr))).2
        _ = (rows \ A).card := by simp
    have hcrows : A.card + (rows \ A).card = t := by
      simpa [hrc] using card_add_sdiff hArows
    omega
  exact hfree (hasAllOnes_of_sum_rowZeros_le M hn rows hrc hsum_rows)

private theorem upperBound_two_t (t : ℕ) (ht : 1 ≤ t) :
    UpperBound (2 * t) t (4 * (t * t) - (3 * t + 1)) := by
  intro M hfree
  have hones_eq : onesRect M = ones M := rfl
  have htotal := onesRect_add_sum_rowZeros M
  suffices hzeros : 3 * t + 1 ≤ ∑ r : Fin (2 * t), rowZeros M r by
    rw [hones_eq] at htotal
    have hmul : (2 * t) * (2 * t) = 4 * (t * t) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm t 2 t, ← Nat.mul_assoc]
    omega
  have hrow_ge : ∀ rows : Finset (Fin (2 * t)), rows.card = t →
      t + 1 ≤ ∑ r ∈ rows, rowZeros M r := by
    intro rows hrc
    by_contra hlt
    exact hfree (hasAllOnes_of_sum_rowZeros_le M (by omega) rows hrc (by omega))
  let B : Finset (Fin (2 * t)) := Finset.univ.filter fun r => rowZeros M r ≤ 1
  have hBt : B.card ≤ t - 1 := by
    by_contra hlt
    have htB : t ≤ B.card := by omega
    obtain ⟨rows, hrowsB, hrc⟩ := Finset.exists_subset_card_eq htB
    have hle1 : ∑ r ∈ rows, rowZeros M r ≤ t := by
      calc ∑ r ∈ rows, rowZeros M r
          ≤ ∑ _r ∈ rows, 1 := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp (hrowsB hr)).2
        _ = rows.card := by simp
        _ = t := hrc
    have hgt := hrow_ge rows hrc
    omega
  have huniv_card : t ≤ (Finset.univ : Finset (Fin (2 * t))).card := by
    simp; omega
  obtain ⟨S, hBS, _, hSc⟩ := extend_subset_card (Finset.subset_univ B) (by omega) huniv_card
  have hS_lb := hrow_ge S hSc
  have hcS : S.card + (Finset.univ \ S).card = 2 * t := by
    simpa [Finset.card_univ, Fintype.card_fin] using card_add_sdiff (Finset.subset_univ S)
  have hcompl_lb : 2 * t ≤ ∑ r ∈ Finset.univ \ S, rowZeros M r := by
    calc 2 * t
        = 2 * (Finset.univ \ S).card := by omega
      _ = ∑ _r ∈ Finset.univ \ S, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ r ∈ Finset.univ \ S, rowZeros M r := Finset.sum_le_sum fun r hr => by
            have hnotS := (Finset.mem_sdiff.mp hr).2
            by_contra hle1
            exact hnotS (hBS (Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩))
  have hs := Finset.sum_sdiff (Finset.subset_univ S) (f := rowZeros M)
  omega

/-! ## Certificate Helper Combinators -/

private theorem roman_cert {n t k u : ℕ} (ht : 1 ≤ t) (hk : t - 1 ≤ k)
    (hu : romanFormula n n t k = u) : UpperBound n t u := by
  subst hu
  exact upperBound_of_rect (upperBoundRect_roman n n t k ht hk)

private theorem roman_del_cert {m n t k steps u : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hk : t - 1 ≤ k) (hadd : m + steps = n)
    (hu : iterRowDel m steps (romanFormula m n t k) = u) : UpperBound n t u := by
  subst hadd hu
  exact upperBound_of_rect (upperBoundRect_iterRowDel hm (upperBoundRect_roman m (m + steps) t k ht hk))

private theorem le_two_t_sub_one_cert {n t u : ℕ} (ht : 1 ≤ t) (hn : t ≤ n)
    (hu : n * n - (2 * n - 2 * t + 1) = u) : UpperBound n t u := by
  subst hu
  exact upperBound_le_two_t_sub_one n t ht hn

private theorem two_t_cert {n t u : ℕ} (ht : 1 ≤ t) (hn : 2 * t = n)
    (hu : 4 * (t * t) - (3 * t + 1) = u) : UpperBound n t u := by
  subst hn hu
  exact upperBound_two_t t ht

/-! ## Public Certified Bounds (43 Theorems) -/

-- Group 1: Strictly improving bounds on the t = 3 frontier (5)
public theorem upper_25_3 : UpperBound 25 3 283 :=
  roman_cert (k := 11) (by omega) (by omega) rfl

public theorem upper_26_3 : UpperBound 26 3 302 :=
  roman_cert (k := 11) (by omega) (by omega) rfl

public theorem upper_27_3 : UpperBound 27 3 320 :=
  roman_del_cert (m := 24) (k := 10) (steps := 3) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_28_3 : UpperBound 28 3 341 :=
  roman_cert (k := 12) (by omega) (by omega) rfl

public theorem upper_29_3 : UpperBound 29 3 362 :=
  roman_cert (k := 12) (by omega) (by omega) rfl

-- Group 2: Filling previously missing (null) upper bounds (8)
public theorem upper_33_2 : UpperBound 33 2 203 :=
  roman_cert (k := 6) (by omega) (by omega) rfl

public theorem upper_34_2 : UpperBound 34 2 212 :=
  roman_cert (k := 6) (by omega) (by omega) rfl

public theorem upper_35_2 : UpperBound 35 2 221 :=
  roman_cert (k := 6) (by omega) (by omega) rfl

public theorem upper_36_2 : UpperBound 36 2 231 :=
  roman_cert (k := 6) (by omega) (by omega) rfl

public theorem upper_37_2 : UpperBound 37 2 239 :=
  roman_del_cert (m := 26) (k := 4) (steps := 11) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_38_2 : UpperBound 38 2 247 :=
  roman_del_cert (m := 20) (k := 3) (steps := 18) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_39_2 : UpperBound 39 2 256 :=
  roman_del_cert (m := 26) (k := 4) (steps := 13) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_30_3 : UpperBound 30 3 381 :=
  roman_del_cert (m := 24) (k := 10) (steps := 6) (by omega) (by omega) (by omega) (by omega) rfl

-- Group 3A: Closed-form bounds for t + 1 ≤ n ≤ 2t - 1 (10)
public theorem upper_3_2 : UpperBound 3 2 6 :=
  le_two_t_sub_one_cert (by omega) (by omega) rfl

public theorem upper_4_3 : UpperBound 4 3 13 :=
  le_two_t_sub_one_cert (by omega) (by omega) rfl

public theorem upper_5_3 : UpperBound 5 3 20 :=
  le_two_t_sub_one_cert (by omega) (by omega) rfl

public theorem upper_5_4 : UpperBound 5 4 22 :=
  le_two_t_sub_one_cert (by omega) (by omega) rfl

public theorem upper_6_4 : UpperBound 6 4 31 :=
  le_two_t_sub_one_cert (by omega) (by omega) rfl

public theorem upper_7_4 : UpperBound 7 4 42 :=
  le_two_t_sub_one_cert (by omega) (by omega) rfl

public theorem upper_6_5 : UpperBound 6 5 33 :=
  le_two_t_sub_one_cert (by omega) (by omega) rfl

public theorem upper_7_5 : UpperBound 7 5 44 :=
  le_two_t_sub_one_cert (by omega) (by omega) rfl

public theorem upper_8_5 : UpperBound 8 5 57 :=
  le_two_t_sub_one_cert (by omega) (by omega) rfl

public theorem upper_9_5 : UpperBound 9 5 72 :=
  le_two_t_sub_one_cert (by omega) (by omega) rfl

-- Group 3B: Closed-form bounds for n = 2t (4)
public theorem upper_4_2 : UpperBound 4 2 9 :=
  two_t_cert (by omega) (by omega) rfl

public theorem upper_6_3 : UpperBound 6 3 26 :=
  two_t_cert (by omega) (by omega) rfl

public theorem upper_8_4 : UpperBound 8 4 51 :=
  two_t_cert (by omega) (by omega) rfl

public theorem upper_10_5 : UpperBound 10 5 84 :=
  two_t_cert (by omega) (by omega) rfl

-- Group 3C: Roman and row-deletion bounds for t = 2 (16)
public theorem upper_5_2 : UpperBound 5 2 12 :=
  roman_cert (k := 2) (by omega) (by omega) rfl

public theorem upper_6_2 : UpperBound 6 2 16 :=
  roman_cert (k := 2) (by omega) (by omega) rfl

public theorem upper_7_2 : UpperBound 7 2 21 :=
  roman_cert (k := 3) (by omega) (by omega) rfl

public theorem upper_13_2 : UpperBound 13 2 52 :=
  roman_cert (k := 4) (by omega) (by omega) rfl

public theorem upper_21_2 : UpperBound 21 2 105 :=
  roman_cert (k := 5) (by omega) (by omega) rfl

public theorem upper_31_2 : UpperBound 31 2 186 :=
  roman_cert (k := 6) (by omega) (by omega) rfl

public theorem upper_10_2 : UpperBound 10 2 34 :=
  roman_del_cert (m := 7) (k := 2) (steps := 3) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_11_2 : UpperBound 11 2 39 :=
  roman_del_cert (m := 8) (k := 2) (steps := 3) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_12_2 : UpperBound 12 2 45 :=
  roman_del_cert (m := 11) (k := 3) (steps := 1) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_18_2 : UpperBound 18 2 81 :=
  roman_del_cert (m := 10) (k := 2) (steps := 8) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_19_2 : UpperBound 19 2 88 :=
  roman_del_cert (m := 14) (k := 3) (steps := 5) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_20_2 : UpperBound 20 2 96 :=
  roman_del_cert (m := 19) (k := 4) (steps := 1) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_28_2 : UpperBound 28 2 156 :=
  roman_del_cert (m := 17) (k := 3) (steps := 11) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_29_2 : UpperBound 29 2 165 :=
  roman_del_cert (m := 23) (k := 4) (steps := 6) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_30_2 : UpperBound 30 2 175 :=
  roman_del_cert (m := 28) (k := 5) (steps := 2) (by omega) (by omega) (by omega) (by omega) rfl

public theorem upper_40_2 : UpperBound 40 2 265 :=
  roman_del_cert (m := 27) (k := 4) (steps := 13) (by omega) (by omega) (by omega) (by omega) rfl

end LeapsInBounds.Proofs.ZarankiewiczUpper
