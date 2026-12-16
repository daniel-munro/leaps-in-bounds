import Mathlib.Algebra.BigOperators.Fin
import LeapsInBounds.Proofs.BookNearDiagonal.BookUpper
import LeapsInBounds.Proofs.BookNearDiagonal.SRG
import LeapsInBounds.Proofs.BookRamseyConference.ModThree
import LeapsInBounds.Proofs.BookRamseyConference.Seidel

/-!
# `R(B_5, B_5) ≤ 21` and `R(B_8, B_8) ≤ 33`

Rousseau and Sheehan ([*On Ramsey numbers for books* (1978)](https://doi.org/10.1002/jgt.3190020110))
show `R(B_k, B_k) ≤ 4k + 2`, with equality only if a conference graph on `4k + 1` vertices exists.
Write `k = a + 1` and `N = 4a + 5`. Take a coloring of `K_N` with no monochromatic `B_k`. The
project's `Goodman.force` and `Goodman.overlap` make the red graph strongly regular with parameters
`(N, 2k, k-1, k)`. Its Seidel border is a symmetric integer matrix of order `N + 1` with square `N I`.
For `N = 21` and `N = 33`, `N` is divisible by 3 but not by 9 and `(N + 1)/2` is odd, so `f18`
excludes it.
-/

namespace LeapsInBounds.Proofs.BookRamseyConference

open Matrix Goodman

/-- `Goodman.total` over `List.range n` as a sum over `Fin n`. -/
theorem total_range {V : List ℕ} {n : ℕ} (hV : V = List.range n) (f : ℕ → ℕ) :
    (total V f : ℤ) = ∑ i : Fin n, (f i : ℤ) := by
  subst hV
  have h1 : ∑ i : Fin n, (f i : ℤ) = ∑ i ∈ Finset.range n, (f i : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun i => (f i : ℤ)) n
  rw [h1, ← Nat.cast_sum]
  congr 1

theorem red_symm (e : ℕ → ℕ → Bool) (sym : ∀ u v, e u v = e v u) (x y : ℕ) :
    red e x y = red e y x := by
  by_cases h : x = y
  · subst h; rfl
  · simp [red, ind, sym x y, h, Ne.symm h]

theorem red_self (e : ℕ → ℕ → Bool) (x : ℕ) : red e x x = 0 := by
  simp [red, ind]

/-- For `N = 4a + 5` with the arithmetic side conditions, every coloring of `K_N` has an edge in
more than `a` monochromatic triangles of its color. -/
theorem no_cap (a r : ℕ) (hr : Odd r) (hcard : 4 * a + 6 = 2 * r)
    (h3 : (3 : ℤ) ∣ 4 * ((a : ℤ) + 1) + 1) (h9 : ¬ (9 : ℤ) ∣ 4 * ((a : ℤ) + 1) + 1)
    (prof : profile (4 * a + 5) a a (2 * a + 2)) (e : ℕ → ℕ → Bool) (sym : ∀ u v, e u v = e v u)
    (cap : ∀ x ∈ List.range (4 * a + 5), ∀ y ∈ List.range (4 * a + 5),
      actual (List.range (4 * a + 5)) e x y ≤ allowance e a a x y) : False := by
  obtain ⟨V, hV⟩ : ∃ V, V = List.range (4 * a + 5) := ⟨_, rfl⟩
  rw [← hV] at cap
  have nd : V.Nodup := hV ▸ List.nodup_range
  have len : V.length = 4 * a + 5 := hV ▸ List.length_range
  have mem : ∀ i : Fin (4 * a + 5), (i : ℕ) ∈ V := fun i => hV ▸ List.mem_range.mpr i.2
  have forced := force nd sym cap (by rw [len]; exact prof)
  have deg : ∀ x ∈ V, degree V e x = 2 * a + 2 := fun x hx => (forced x hx).1
  have sat := fun x hx => (forced x hx).2
  have ov : ∀ x ∈ V, ∀ y ∈ V,
      rr V e x y = if x = y then 2 * a + 2 else if e x y then a else a + 1 := by
    intro x hx y hy
    rw [overlap nd hx hy sym deg sat, len]
    split_ifs <;> omega
  -- The strongly regular graph identities for the red adjacency matrix `A`.
  let m : ℤ := (a : ℤ) + 1
  let A : Matrix (Fin (4 * a + 5)) (Fin (4 * a + 5)) ℤ := of fun i j => (red e i j : ℤ)
  let J : Matrix (Fin (4 * a + 5)) (Fin (4 * a + 5)) ℤ := of fun _ _ => 1
  have hdeg : ∀ i : Fin (4 * a + 5), ∑ z : Fin (4 * a + 5), (red e i z : ℤ) = 2 * m := by
    intro i
    have h := total_range hV (red e i)
    rw [← degree, deg i (mem i)] at h
    rw [← h]
    push_cast
    ring
  have hdeg' : ∀ j : Fin (4 * a + 5), ∑ z : Fin (4 * a + 5), (red e z j : ℤ) = 2 * m := by
    intro j
    rw [← hdeg j]
    exact Finset.sum_congr rfl fun z _ => by rw [red_symm e sym]
  have hAA : A * A = m • 1 - A + m • J := by
    refine Matrix.ext fun i j => ?_
    have hrr : ((rr V e i j : ℕ) : ℤ) = (A * A) i j := by
      unfold rr
      rw [total_range hV]
      simp only [A, Matrix.mul_apply, Matrix.of_apply, Nat.cast_mul]
      exact Finset.sum_congr rfl fun z _ => by rw [red_symm e sym (j : ℕ) z]
    rw [← hrr, ov i (mem i) j (mem j)]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, A, J,
      Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, red_self, Nat.cast_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        mul_one, m]
      ring
    · have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp only [hne, hij, ↓reduceIte]
      cases hc : e i j <;> simp [red, ind, hne, hc, m]
  have hAJ : A * J = (2 * m) • J := by
    refine Matrix.ext fun i j => ?_
    simp only [A, J, Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    exact hdeg i
  have hJA : J * A = (2 * m) • J := by
    refine Matrix.ext fun i j => ?_
    simp only [A, J, Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
      mul_one]
    exact hdeg' j
  have hJJ : J * J = (4 * m + 1) • J := by
    refine Matrix.ext fun i j => ?_
    simp only [J, Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, m]
    push_cast
    ring
  have hJ1 : J *ᵥ (fun _ => 1) = (4 * m + 1) • fun _ => 1 := by
    funext i
    simp [J, mulVec, dotProduct, m]
    ring
  have hA1 : A *ᵥ (fun _ => 1) = (2 * m) • fun _ => 1 := by
    funext i
    simp only [A, mulVec, dotProduct, of_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    exact hdeg i
  have hJ1' : (fun _ => 1) ᵥ* J = (4 * m + 1) • fun _ => 1 := by
    funext j
    simp [J, vecMul, dotProduct, m]
    ring
  have hA1' : (fun _ => 1) ᵥ* A = (2 * m) • fun _ => 1 := by
    funext j
    simp only [A, vecMul, dotProduct, of_apply, one_mul, Pi.smul_apply, smul_eq_mul, mul_one]
    exact hdeg' j
  -- The Seidel border and the mod-3 obstruction.
  let S := J - 1 - 2 • A
  have hSS := seidel_sq A J m hJJ hAJ hJA hAA
  have hrow := seidel_row A J m hJ1 hA1
  have hcol := seidel_col A J m hJ1' hA1'
  have hAsym : Aᵀ = A := Matrix.ext fun i j => by simp [A, red_symm e sym (j : ℕ) i]
  have hJsym : Jᵀ = J := Matrix.ext fun _ _ => rfl
  have hSsym : Sᵀ = S := by
    simp only [S, transpose_sub, transpose_smul, transpose_one, hAsym, hJsym]
  have hcardN : (Fintype.card (Fin (4 * a + 5)) : ℤ) = 4 * m + 1 := by
    simp [m]
    ring
  have hC := border_sq S (4 * m + 1) hcardN hrow hcol hSS
  have hcardC : Fintype.card (Unit ⊕ Fin (4 * a + 5)) = 2 * r := by
    simp
    omega
  exact f18 hr hcardC (border S) (border_symm S hSsym) (4 * m + 1) hC h3 h9

/-- R(B5, B5) ≤ 21. -/
theorem upper_5_5 : LeapsInBounds.BookRamsey.UpperBound 5 5 21 := by
  apply BookUpper.toOfficial
  apply BookPortable.upper_of (r := 4) (b := 4)
  intro e sym cap
  exact no_cap 4 11 ⟨5, rfl⟩ rfl (by norm_num) (by norm_num)
    (by unfold profile; decide +kernel) e sym cap

/-- R(B8, B8) ≤ 33. -/
theorem upper_8_8 : LeapsInBounds.BookRamsey.UpperBound 8 8 33 := by
  apply BookUpper.toOfficial
  apply BookPortable.upper_of (r := 7) (b := 7)
  intro e sym cap
  exact no_cap 7 17 ⟨8, rfl⟩ rfl (by norm_num) (by norm_num)
    (by unfold profile; decide +kernel) e sym cap

end LeapsInBounds.Proofs.BookRamseyConference
