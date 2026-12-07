module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeapsInBounds.Statements.EquiangularLines

/-!
# Core Definitions for Real Equiangular Lines

Compatible with `LeapsInBounds.EquiangularLines`:
- `IsEquiangular x`: unit vectors `x : Fin m → EuclideanSpace ℝ (Fin d)` with constant
  pairwise absolute inner product `a < 1`.
- `LowerBound d k`: existence of `k` equiangular lines in `ℝ^d`.
- `UpperBound d k`: every equiangular line set in `ℝ^d` has size `≤ k`.
- `IsEquiangularWith a x` and `FixedAngleUpperBound a d k`: fixed-angle variants.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.EquiangularLines

open RealInnerProductSpace

/-- The unit vectors `x` span equiangular lines with some common cosine `a < 1`. -/
def IsEquiangular {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ ∃ a : ℝ, a < 1 ∧ ∀ i j, i ≠ j → |⟪x i, x j⟫| = a

/-- `N(d) ≥ k`: some `k` equiangular lines lie in `ℝ^d`. -/
def LowerBound (d k : ℕ) : Prop :=
  ∃ x : Fin k → EuclideanSpace ℝ (Fin d), IsEquiangular x

/-- `N(d) ≤ k`: every set of equiangular lines in `ℝ^d` has at most `k` lines. -/
def UpperBound (d k : ℕ) : Prop :=
  ∀ m, ∀ x : Fin m → EuclideanSpace ℝ (Fin d), IsEquiangular x → m ≤ k

/-- Fixed-angle predicate: unit vectors `x` have pairwise absolute inner product `a`. -/
def IsEquiangularWith {d m : ℕ} (a : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → |⟪x i, x j⟫| = a

/-- Fixed-angle upper bound `N_a(d) ≤ k`. -/
def FixedAngleUpperBound (a : ℝ) (d k : ℕ) : Prop :=
  ∀ m, ∀ x : Fin m → EuclideanSpace ℝ (Fin d), IsEquiangularWith a x → m ≤ k

theorem lowerBound_le_of_upperBound {d k l : ℕ} (hl : LowerBound d k)
    (hu : UpperBound d l) : k ≤ l := by
  obtain ⟨x, hx⟩ := hl
  exact hu k x hx

theorem isEquiangularWith_nonneg {d m : ℕ} {a : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} (hx : IsEquiangularWith a x)
    (hm : 2 ≤ m) : 0 ≤ a := by
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
  have habs := hx.2 ⟨0, by omega⟩ ⟨1, by omega⟩ h01
  linarith [abs_nonneg ⟪x ⟨0, by omega⟩, x ⟨1, by omega⟩⟫]

theorem isEquiangular_to_with {d m : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin d)}
    (hx : IsEquiangular x) : ∃ a : ℝ, a < 1 ∧ IsEquiangularWith a x := by
  rcases hx with ⟨hnorm, a, ha, hip⟩
  exact ⟨a, ha, hnorm, hip⟩

end LeapsInBounds.Proofs.EquiangularLines

namespace LeapsInBounds.Proofs.EquiangularLines

theorem to_leaps_lower {d k : ℕ} (h : LowerBound d k) :
    LeapsInBounds.EquiangularLines.LowerBound d k := h

theorem to_leaps_upper {d k : ℕ} (h : UpperBound d k) :
    LeapsInBounds.EquiangularLines.UpperBound d k := h

end LeapsInBounds.Proofs.EquiangularLines
