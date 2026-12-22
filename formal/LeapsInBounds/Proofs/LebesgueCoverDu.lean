module

public import LeapsInBounds.Statements.LebesgueCover
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-!
# Du's upper bound, from `ℂ` to `EuclideanSpace ℝ (Fin 2)`

The certificate `lebesgue-universal-cover-upper-16881627over20000000` is attested by Palomar,
which checked a proof of `C13b.c13b_lebesgue_universal_cover_ub`
(PALOMAR-2026-12-19-000173 v1, Challenge at
https://github.com/math-optimization-problems/c13b-lebesgue-universal-cover-constant/blob/a2aa324bf986d3b2ca55a89d92ffbc58abf7dcf4/upper-bound-lean/Challenge.lean).
Its plane is `ℂ`. This file copies the Challenge's definitions (under `Du` here), states the
second half of its theorem as `DuUpper`, and proves that it implies `RadicalUpperBound` here,
along the linear isometry `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` given by the orthonormal basis
`1, i`, which preserves volume. Du's theorem itself isn't proved here.
-/

public section

namespace LeapsInBounds.Proofs.LebesgueCoverDu

open Set MeasureTheory

/-! ### The Challenge's definitions -/

namespace Du

/-- The Challenge's `C13b.HasUnitDiameter`. -/
def HasUnitDiameter (S : Set ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1

/-- The Challenge's `C13b.Covers`. -/
def Covers (K S : Set ℂ) : Prop :=
  ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K

/-- The Challenge's `C13b.IsUniversalCover`. -/
def IsUniversalCover (K : Set ℂ) : Prop :=
  ∀ S : Set ℂ, HasUnitDiameter S → Covers K S

/-- The Challenge's `C13b.IsConvexUniversalCover`. -/
def IsConvexUniversalCover (K : Set ℂ) : Prop :=
  Convex ℝ K ∧ IsUniversalCover K

end Du

/-- The second half of the Challenge's `C13b.c13b_lebesgue_universal_cover_ub`. -/
def DuUpper : Prop :=
  ∃ K : Set ℂ, Du.IsConvexUniversalCover K ∧
    volume K < ENNReal.ofReal (16881627 / 20000000 : ℝ)

/-! ### The transfer -/

open LebesgueCover

/-- `ℂ` as the Euclidean plane, by the orthonormal basis `1, i`. -/
noncomputable def e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

lemma volume_symm_preimage (K : Set ℂ) : volume (e.symm ⁻¹' K) = volume K :=
  e.symm.measurePreserving.measure_preimage_emb
    e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding K

/-- A convex universal cover in the Challenge's sense gives one here. -/
lemma cover_of_du {K : Set ℂ} (hK : Du.IsConvexUniversalCover K) :
    IsUniversalCover (e.symm ⁻¹' K) := by
  refine ⟨hK.1.linear_preimage e.symm.toLinearEquiv.toLinearMap, fun A hA hd => ?_⟩
  have hdiam : Du.HasUnitDiameter (e.symm '' A) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [e.symm.dist_map]
    exact (Metric.dist_le_diam_of_mem hA hx hy).trans hd
  obtain ⟨g, hg⟩ := hK.2 _ hdiam
  refine ⟨e.symm.toIsometryEquiv.trans (g.trans e.toIsometryEquiv), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simp only [mem_preimage, IsometryEquiv.trans_apply]
  have : g (e.symm x) ∈ K := hg ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  simpa using this

/-- Du's upper bound gives `16881627 / 20000000` here. -/
theorem upper (h : DuUpper) : RadicalUpperBound [(16881627, 1)] 20000000 := by
  obtain ⟨K, hK, hvol⟩ := h
  refine ⟨by simp [radical]; positivity, e.symm ⁻¹' K, cover_of_du hK, ?_⟩
  rw [volume_symm_preimage]
  simpa [radical] using hvol.le

end LeapsInBounds.Proofs.LebesgueCoverDu
