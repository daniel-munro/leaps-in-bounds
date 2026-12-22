module

public import LeapsInBounds.Statements.LebesgueCover

/-!
# Tomar's lower bound

Tomar (2026, doi:10.5281/zenodo.23509970) proves `0.8366 ≤ Λ` for Lebesgue's universal covering
problem in Lean 4, in https://github.com/tejasvi/lebesgue-cover-bound, as
`LebesgueCover.K11.main5K` at commit 10af98606c98ca9ffd0d9f402cae1e2efe74b792. This file copies
his definitions from `formal/lean/LebesgueCover/Defs.lean` (under `Tomar` here), and proves that
his theorem implies `RadicalLowerBound` here. Checking his theorem takes about 80,000 hours of
processor time, so it isn't proved here.
-/

public section

namespace LeapsInBounds.Proofs.LebesgueCoverTomar

open MeasureTheory LebesgueCover

namespace Tomar

/-- Tomar's `LebesgueCover.IsUniversalCover`. -/
def IsUniversalCover (Ω : Set Plane) : Prop :=
  Convex ℝ Ω ∧ ∀ S : Set Plane, Metric.ediam S ≤ 1 → ∃ φ : Plane ≃ᵢ Plane, φ '' S ⊆ Ω

/-- Tomar's `LebesgueCover.lebesgueConstant`. -/
noncomputable def lebesgueConstant : ENNReal :=
  ⨅ (Ω : Set Plane) (_ : IsUniversalCover Ω), volume Ω

/-- Tomar's `LebesgueCover.Main5Statement`, the type of `LebesgueCover.K11.main5K`. -/
def Main5Statement : Prop := ENNReal.ofReal (8366 / 10000) ≤ lebesgueConstant

end Tomar

/-- A universal cover here is one in Tomar's sense. -/
lemma tomar_of_cover {U : Set Plane} (hU : IsUniversalCover U) : Tomar.IsUniversalCover U := by
  refine ⟨hU.1, fun S hS => hU.2 S ?_ ?_⟩
  · exact Metric.isBounded_iff_ediam_ne_top.2 (ne_top_of_le_ne_top ENNReal.one_ne_top hS)
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hS)

/-- Tomar's bound gives `0.8366` here. -/
theorem lower (h : Tomar.Main5Statement) : RadicalLowerBound [(4183, 1)] 5000 := by
  intro U hU
  have h1 : Tomar.lebesgueConstant ≤ volume U := iInf₂_le U (tomar_of_cover hU)
  have h2 : radical [(4183, 1)] 5000 = 8366 / 10000 := by simp [radical]; norm_num
  rw [h2]
  exact h.trans h1

end LeapsInBounds.Proofs.LebesgueCoverTomar
