module

public import LeapsInBounds.Statements.SpherePacking

/-!
# Sphere packing density in one dimension

No packing covers more than all of space: the balls' part of the ball of
radius `R` is at most that ball, so every packing has density at most `1`.
With the packing of unit intervals centered at the even integers, this gives
`Δ₁ = 1`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.SpherePackingOne

open LeapsInBounds.SpherePacking MeasureTheory Filter

theorem density_le_one {n : ℕ} (X : Set (Space n)) : density X ≤ 1 := by
  refine limsup_le_iSup.trans (iSup_le fun R => ?_)
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono Set.inter_subset_right)

/-- `Δ₁ ≤ 1`. -/
theorem upper : RadicalUpperBound 1 [(1, 1)] 1 := by
  intro X _
  have h : radical [(1, 1)] 1 = 1 := by simp [radical]
  rw [h, ENNReal.ofReal_one]
  exact density_le_one X

end LeapsInBounds.Proofs.SpherePackingOne
