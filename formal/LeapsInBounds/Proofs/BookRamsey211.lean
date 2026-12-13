import LeapsInBounds.Proofs.BookNearDiagonal.BookUpper
import LeapsInBounds.Proofs.BookNearDiagonal.SRG
import LeapsInBounds.Proofs.BookRamsey211Det

/-!
# `R(B_2, B_11) ≤ 28`

Suppose a coloring of `K_28` has no red `B_2` and no blue `B_11`. The counting argument of Rousseau and Sheehan
([*On Ramsey numbers for books* (1978)](https://doi.org/10.1002/jgt.3190020110)) is tight here: the project's
`Goodman.force` shows that every red degree is `12` and that every red edge lies in exactly one red triangle and every
blue edge in exactly ten blue triangles. By `Goodman.overlap`, the red adjacency matrix `A` then satisfies
`A² = 12 I + A + 8 (J - I - A)`, so `M = 2A + 7I` satisfies `M² = 65 I + 32 J`.

Taking determinants, `det(M)² = det(65 I + 32 J) = 65^27 · 961` by the matrix determinant lemma. The right side is
not a perfect square, which is a contradiction.
-/

namespace LeapsInBounds.Proofs.BookRamsey211

open Goodman Matrix

/-- At `N = 28` with at most one red and ten blue triangles per edge, only red degree `12` reaches the counting
bound, and only with no parity slack. -/
theorem profile_2_11 : profile 28 1 10 12 := by unfold profile; decide +kernel

private theorem total_range (f : ℕ → ℕ) (n : ℕ) :
    total (List.range n) f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f i) n]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, Finset.sum_range_succ, ← ih]
    simp [total, List.map_append, List.sum_append]

/-- No symmetric coloring of 28 vertices has these red codegrees. -/
theorem no_coloring (e : ℕ → ℕ → Bool) (sym : ∀ u v, e u v = e v u)
    (rrv : ∀ x ∈ List.range 28, ∀ y ∈ List.range 28,
      rr (List.range 28) e x y = if x = y then 12 else if e x y then 1 else 8) : False := by
  let A : Matrix (Fin 28) (Fin 28) ℤ := Matrix.of fun i j => (red e i j : ℤ)
  let M : Matrix (Fin 28) (Fin 28) ℤ := 2 • A + 7 • 1
  have redsym (i j : ℕ) : red e i j = red e j i := by
    unfold red ind; rw [sym i j, bne_comm]
  have sq (i j : Fin 28) : (A * A) i j = if i = j then 12 else if e i j then 1 else 8 := by
    have h := rrv i (List.mem_range.mpr i.isLt) j (List.mem_range.mpr j.isLt)
    rw [rr, total_range] at h
    have : (A * A) i j = ((∑ k : Fin 28, red e i k * red e j k : ℕ) : ℤ) := by
      simp only [A, Matrix.mul_apply, Matrix.of_apply]; push_cast
      exact Finset.sum_congr rfl (fun k _ => by rw [redsym k j])
    rw [this, h]
    by_cases hij : i = j
    · subst hij; simp
    · have hv : (i : ℕ) ≠ j := fun c => hij (Fin.ext c)
      simp only [hij, hv, ite_false]
      split <;> simp
  have hM : M * M = 65 • 1 + 32 • Matrix.of (fun _ _ => (1 : ℤ)) := by
    have expand : M * M = 4 • (A * A) + 28 • A + 49 • 1 := by
      simp only [M, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [expand]
    ext i j
    have s := sq i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, A, s]
    by_cases h : i = j
    · subst h; simp [red, ind]
    · have hv : (i : ℕ) ≠ j := fun c => h (Fin.ext c)
      cases c : e i j <;> simp [h, red, ind, hv, c]
  exact no_matrix M hM

/-- `R(B_2, B_11) ≤ 28`. -/
theorem upper_2_11 : BookRamsey.UpperBound 2 11 28 := by
  apply BookUpper.toOfficial
  apply BookPortable.upper_of (r := 1) (b := 10)
  intro e sym cap
  have nd : (List.range 28).Nodup := List.nodup_range
  have f := force nd sym cap (by simpa using profile_2_11)
  apply no_coloring e sym
  intro x hx y hy
  have := overlap nd hx hy sym (fun u hu => (f u hu).1) (fun u hu => (f u hu).2)
  simpa using this

end LeapsInBounds.Proofs.BookRamsey211
