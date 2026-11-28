module

public import LeapsInBounds.Statements.MoserWorm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-!
# Keller's bounds, from `ℂ` to `EuclideanSpace ℝ (Fin 2)`

Keller (2026, arXiv:2609.21968) proves `0.239 ≤ C ≤ 7170601298323360123534337 /
29109471743520000000000000` for Moser's worm problem in Lean 4, in
https://github.com/ethan-keller/moser-worm-improved-bounds (Apache-2.0), as
`MoserWorm.lower_bound` and `MoserWorm.upper_bound` at commit
9a3394130fe4f7b1df6ffdeffda16601795d9ce4. His plane is `ℂ`. This file copies
his definitions from `MoserWorm/Common/Defs.lean` (under `Keller` here), states
his two theorems as `KellerLower` and `KellerUpper`, and proves that they imply
`RadicalLowerBound` and `RadicalUpperBound` here, along the linear isometry
`ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` given by the orthonormal basis `1, i`,
which preserves volume.

Keller's theorems take hours of kernel checking on many cores, so they're not
proved here: this file proves only the transfer.
-/

public section

namespace LeapsInBounds.Proofs.MoserWormKeller

open Set MeasureTheory

/-! ### Keller's definitions, copied from `MoserWorm/Common/Defs.lean` -/

namespace Keller

/-- The unit interval. -/
abbrev I01 : Set ℝ := Icc 0 1

/-- Keller's `MoserWorm.arcLength`. -/
noncomputable def arcLength (γ : ℝ → ℂ) : ENNReal := eVariationOn γ I01

/-- Keller's `MoserWorm.trace`. -/
def trace (γ : ℝ → ℂ) : Set ℂ := γ '' I01

/-- Keller's `MoserWorm.IsUnitArc`. -/
def IsUnitArc (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ I01 ∧ arcLength γ = 1

/-- Keller's `MoserWorm.Covers`. -/
def Covers (K : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ∃ g : ℂ ≃ᵢ ℂ, g '' trace γ ⊆ K

/-- Keller's `MoserWorm.IsUniversalCover`. -/
def IsUniversalCover (K : Set ℂ) : Prop :=
  ∀ γ, IsUnitArc γ → Covers K γ

/-- Keller's `MoserWorm.IsConvexUniversalCover`. -/
def IsConvexUniversalCover (K : Set ℂ) : Prop :=
  Convex ℝ K ∧ IsUniversalCover K

end Keller

/-- The type of Keller's `MoserWorm.lower_bound`. -/
def KellerLower : Prop :=
  ∀ K : Set ℂ, Keller.IsConvexUniversalCover K →
    ENNReal.ofReal (239 / 1000 : ℝ) ≤ volume K

/-- The type of Keller's `MoserWorm.upper_bound`, with his quadrilateral
`Kquad` existentially quantified and his `areaK` unfolded. -/
def KellerUpper : Prop :=
  ∃ K : Set ℂ, Keller.IsConvexUniversalCover K ∧
    volume K = ENNReal.ofReal
      (7170601298323360123534337 / 29109471743520000000000000 : ℝ)

/-! ### The transfer -/

open MoserWorm

/-- `ℂ` as the Euclidean plane, by the orthonormal basis `1, i`. -/
noncomputable def e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

lemma volume_preimage (U : Set Plane) : volume (e ⁻¹' U) = volume U :=
  e.measurePreserving.measure_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding U

lemma eVariationOn_comp {E F : Type*} [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] (f : E ≃ᵢ F) (γ : ℝ → E) (s : Set ℝ) :
    eVariationOn (f ∘ γ) s = eVariationOn γ s := by
  apply le_antisymm
  · simpa using (f.isometry.lipschitzWith.lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (g := γ) (s := s) (mapsTo_univ _ _)
  · have := (f.symm.isometry.lipschitzWith.lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (g := f ∘ γ) (s := s) (mapsTo_univ _ _)
    simpa [Function.comp_def] using this

/-- A worm cover here pulls back to a convex universal cover in Keller's
sense. -/
lemma keller_of_wormCover {U : Set Plane} (hU : IsWormCover U) :
    Keller.IsConvexUniversalCover (e ⁻¹' U) := by
  refine ⟨hU.1.linear_preimage e.toLinearEquiv.toLinearMap, fun γ hγ => ?_⟩
  have harc : IsUnitArc (e ∘ γ) :=
    ⟨e.continuous.comp_continuousOn hγ.1,
      (eVariationOn_comp e.toIsometryEquiv γ _).trans hγ.2⟩
  obtain ⟨f, hf⟩ := hU.2 _ harc
  refine ⟨e.toIsometryEquiv.trans (f.trans e.toIsometryEquiv.symm), ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  simp only [mem_preimage, IsometryEquiv.trans_apply]
  have : f (e (γ t)) ∈ U := hf ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  simpa using this

/-- A convex universal cover in Keller's sense pushes forward to a worm cover
here. -/
lemma wormCover_of_keller {K : Set ℂ} (hK : Keller.IsConvexUniversalCover K) :
    IsWormCover (e.symm ⁻¹' K) := by
  refine ⟨hK.1.linear_preimage e.symm.toLinearEquiv.toLinearMap, fun γ hγ => ?_⟩
  have harc : Keller.IsUnitArc (e.symm ∘ γ) :=
    ⟨e.symm.continuous.comp_continuousOn hγ.1,
      (eVariationOn_comp e.symm.toIsometryEquiv γ _).trans hγ.2⟩
  obtain ⟨g, hg⟩ := hK.2 _ harc
  refine ⟨e.symm.toIsometryEquiv.trans (g.trans e.toIsometryEquiv), ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  simp only [mem_preimage, IsometryEquiv.trans_apply]
  have : g (e.symm (γ t)) ∈ K := hg ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  simpa using this

lemma volume_symm_preimage (K : Set ℂ) : volume (e.symm ⁻¹' K) = volume K := by
  have : e.symm ⁻¹' K = e '' K := (e.toEquiv.image_eq_preimage_symm K).symm
  rw [← volume_preimage, this, e.injective.preimage_image]

/-- Keller's lower bound gives `0.239` here. -/
theorem lower (h : KellerLower) : RadicalLowerBound [(239, 1)] 1000 := by
  intro U hU
  have := h _ (keller_of_wormCover hU)
  rw [volume_preimage] at this
  simpa [radical] using this

/-- Keller's upper bound gives his quadrilateral's area here. -/
theorem upper (h : KellerUpper) :
    RadicalUpperBound [(7170601298323360123534337, 1)]
      29109471743520000000000000 := by
  obtain ⟨K, hK, hvol⟩ := h
  refine ⟨by simp [radical]; positivity, e.symm ⁻¹' K, wormCover_of_keller hK, ?_⟩
  rw [volume_symm_preimage, hvol]
  simp [radical]

end LeapsInBounds.Proofs.MoserWormKeller
