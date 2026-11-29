module

public import LeapsInBounds.Statements.Heilbronn
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Heilbronn upper bounds from the number of hull vertices

For `n ≥ 3` points in a convex region `K`, every three of them forming a
triangle of area at least `b > 0`, let `h` be the number of vertices of their
convex hull (`hullCount`). Two bounds on `b` hold at once:

* the points have a triangulation with `2n − h − 2` triangles with pairwise
  disjoint interiors inside `K` (`exists_triangulation`, built by a fan and
  scan over the angular order), so `b ≤ area K / (2n − h − 2)`
  (`le_of_hullCount`);
* the `h` hull vertices form a strictly convex polygon (`exists_hull_chain`),
  which has an ear (three consecutive vertices) of small area: at most `8/h²`
  in the unit square, whose convex polygons have L1 perimeter at most 4
  (`le_of_convexChain`), and at most `9/(2h²)` in the triangle with vertices
  `(0, 0)`, `(1, 0)`, `(0, 1)`, whose convex polygons have perimeter at most 3
  in the hexagonal norm `N(u) = (|u.x| + |u.y| + |u.x + u.y|)/2`, for which
  `|det(u, v)| ≤ N(u) N(v)` (`exists_small_triangle_of_convexChain_tri`).

Few hull vertices make the first bound small and many make the second small,
so `H(n) ≤ max_h min(1/(2n − h − 2), 8/h²)` and, as a fraction of the area of
the triangle, `Δ(n) ≤ max_h min(1/(2n − h − 2), 9/h²)`, over `3 ≤ h ≤ n`. For
a given `n` and value `p/q` the check over `h` is decided on natural numbers
(`square_upperBound_hull`, `triangle_upperBound_hull`). The bounds proved here
are `square_upper_n` for `10 ≤ n ≤ 36` and `triangle_upper_n` for
`9 ≤ n ≤ 36`, stated with the trusted `SquareRadicalUpperBound` and
`TriangleRadicalUpperBound`.

The geometry is extracted from the library LeanComputationalGeometry
(`Extremal/HeilbronnHull.lean` and the files it uses), keeping only the
declarations these theorems use; each part is marked with the file it comes
from. Its definitions of `unitSquare`, `unitTriangle`, `IsSpread`,
`UpperBound` and `heilbronnArea` restate those of
`LeapsInBounds.Statements.Heilbronn` symbol for symbol, so the final step to
the trusted statements is by unfolding (`square_upper_of_check`,
`triangle_upper_of_check`).
-/

@[expose] public section

-- From LeanComputationalGeometry/Point.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull

/-- A point of the plane: Mathlib's `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Point2D := EuclideanSpace ℝ (Fin 2)

namespace Point2D

/-- The point with coordinates `(x, y)`. -/
noncomputable def mk (x y : ℝ) : Point2D := !₂[x, y]

/-- The first coordinate. -/
def x (p : Point2D) : ℝ := p 0

/-- The second coordinate. -/
def y (p : Point2D) : ℝ := p 1

@[simp] theorem x_mk (x y : ℝ) : (mk x y).x = x := rfl
@[simp] theorem y_mk (x y : ℝ) : (mk x y).y = y := rfl

@[simp] theorem x_add (p q : Point2D) : (p + q).x = p.x + q.x := rfl
@[simp] theorem y_add (p q : Point2D) : (p + q).y = p.y + q.y := rfl
@[simp] theorem x_sub (p q : Point2D) : (p - q).x = p.x - q.x := rfl
@[simp] theorem y_sub (p q : Point2D) : (p - q).y = p.y - q.y := rfl
@[simp] theorem x_neg (p : Point2D) : (-p).x = -p.x := rfl
@[simp] theorem y_neg (p : Point2D) : (-p).y = -p.y := rfl
@[simp] theorem x_smul (c : ℝ) (p : Point2D) : (c • p).x = c * p.x := rfl
@[simp] theorem y_smul (c : ℝ) (p : Point2D) : (c • p).y = c * p.y := rfl
@[simp] theorem x_zero : (0 : Point2D).x = 0 := rfl
@[simp] theorem y_zero : (0 : Point2D).y = 0 := rfl

/-- A point is determined by its coordinates. -/
@[ext] theorem ext {p q : Point2D} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

@[fun_prop] theorem continuous_x : Continuous Point2D.x := PiLp.continuous_apply 2 _ 0

@[fun_prop] theorem continuous_y : Continuous Point2D.y := PiLp.continuous_apply 2 _ 1

end Point2D

end LeapsInBounds.Proofs.HeilbronnHull
end

-- From LeanComputationalGeometry/Orientation.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull

open Point2D

/-- The cross product of two plane vectors. -/
def cross (u v : Point2D) : ℝ := u.x * v.y - u.y * v.x

@[simp] theorem cross_self (u : Point2D) : cross u u = 0 := by
  unfold cross; ring

@[simp] theorem cross_zero_left (u : Point2D) : cross 0 u = 0 := by
  simp [cross]

@[simp] theorem cross_zero_right (u : Point2D) : cross u 0 = 0 := by
  simp [cross]

theorem cross_smul_right (c : ℝ) (u v : Point2D) : cross u (c • v) = c * cross u v := by
  simp only [cross, x_smul, y_smul]; ring

/-- The orientation of `a, b, c`: twice the signed area of the triangle. -/
def orient (a b c : Point2D) : ℝ := cross (b - a) (c - a)

theorem orient_def (a b c : Point2D) :
    orient a b c = (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x) := rfl

theorem orient_swap₁₂ (a b c : Point2D) : orient b a c = -orient a b c := by
  simp only [orient_def]; ring

theorem orient_swap₂₃ (a b c : Point2D) : orient a c b = -orient a b c := by
  simp only [orient_def]; ring

/-- A cyclic permutation keeps the orientation. -/
theorem orient_rotate (a b c : Point2D) : orient b c a = orient a b c := by
  simp only [orient_def]; ring

@[simp] theorem orient_self₁₂ (a c : Point2D) : orient a a c = 0 := by
  simp [orient]

@[simp] theorem orient_self₂₃ (a b : Point2D) : orient a b b = 0 := by
  simp [orient]

@[simp] theorem orient_self₁₃ (a b : Point2D) : orient a b a = 0 := by
  simp [orient]

/-- Along the line from `p` to `q`, the orientation interpolates linearly. -/
theorem orient_lineMap (a b p q : Point2D) (t : ℝ) :
    orient a b ((1 - t) • p + t • q) = (1 - t) * orient a b p + t * orient a b q := by
  simp only [orient_def, x_add, y_add, x_smul, y_smul]; ring

/-- The orientation is continuous in the last point. -/
@[fun_prop] theorem continuous_orient (a b : Point2D) : Continuous fun p => orient a b p := by
  simp only [orient_def]
  fun_prop

/-- Moving `p` by `w` changes the orientation by `cross (b - a) w`. -/
theorem orient_add (a b p w : Point2D) : orient a b (p + w) = orient a b p + cross (b - a) w := by
  simp only [orient_def, cross, x_add, y_add, x_sub, y_sub]
  ring

end LeapsInBounds.Proofs.HeilbronnHull
end

-- From LeanComputationalGeometry/Extremal.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull

/-- The area of the triangle `p q r` as Leaps in Bounds states it. -/
noncomputable def heilbronnArea (p q r : Point2D) : ℝ :=
  |(q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)| / 2

theorem heilbronnArea_eq_orient (p q r : Point2D) :
    heilbronnArea p q r = |orient p q r| / 2 := by
  simp only [heilbronnArea, orient, cross, Point2D.x_sub, Point2D.y_sub]
  simp only [Point2D.x, Point2D.y]
  congr 2
  ring

end LeapsInBounds.Proofs.HeilbronnHull
end

-- From LeanComputationalGeometry/Triangle.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull

open Set Point2D

/-- Three vertices, in order. -/
structure Triangle where
  a : Point2D
  b : Point2D
  c : Point2D

namespace Triangle

variable (T : Triangle)

/-- Twice the signed area: the orientation of the vertices. -/
def signedArea2 : ℝ := orient T.a T.b T.c

/-- The vertices turn counterclockwise. -/
def IsCCW : Prop := 0 < T.signedArea2

/-- The closed triangle: the convex hull of the vertices. -/
def toSet : Set Point2D := convexHull ℝ {T.a, T.b, T.c}

/-- `p` is on the left of, or on, each edge. For a counterclockwise triangle
this is membership (`mem_toSet_iff_containsTest`). -/
def ContainsTest (p : Point2D) : Prop :=
  0 ≤ orient T.a T.b p ∧ 0 ≤ orient T.b T.c p ∧ 0 ≤ orient T.c T.a p

/-- `p` is strictly on the left of each edge. -/
def StrictContainsTest (p : Point2D) : Prop :=
  0 < orient T.a T.b p ∧ 0 < orient T.b T.c p ∧ 0 < orient T.c T.a p

/-- The orientations against the three edges sum to the triangle's. -/
theorem orient_sum (p : Point2D) :
    orient T.b T.c p + orient T.c T.a p + orient T.a T.b p = T.signedArea2 := by
  simp only [signedArea2, orient_def]
  ring

/-- Barycentric coordinates: the orientations against the edges weight the
vertices to give the point. -/
theorem orient_smul_sum (p : Point2D) :
    orient T.b T.c p • T.a + orient T.c T.a p • T.b + orient T.a T.b p • T.c =
      T.signedArea2 • p := by
  apply Point2D.ext <;>
  · simp only [signedArea2, orient_def, x_add, y_add, x_smul, y_smul]
    ring

end Triangle

/-- The closed left half-plane of the line through `a` and `b` is convex. -/
theorem convex_left (a b : Point2D) : Convex ℝ {p | 0 ≤ orient a b p} := by
  intro x hx y hy α β hα hβ hαβ
  obtain rfl : α = 1 - β := by linarith
  simp only [mem_ofPred_eq, orient_lineMap] at hx hy ⊢
  nlinarith [mul_nonneg hα hx, mul_nonneg hβ hy]

namespace Triangle

variable {T : Triangle}

/-- For a counterclockwise triangle, a point is in it exactly when it is on
the left of, or on, each edge. -/
theorem mem_toSet_iff_containsTest (h : T.IsCCW) (p : Point2D) :
    p ∈ T.toSet ↔ T.ContainsTest p := by
  have hA : 0 < orient T.a T.b T.c := h
  constructor
  · intro hp
    have sub : ∀ {u v w : Point2D}, 0 < orient u v w → {u, v, w} ⊆ {x | 0 ≤ orient u v x} := by
      intro u v w huvw
      simp only [insert_subset_iff, singleton_subset_iff, mem_ofPred_eq, orient_self₁₃,
        orient_self₂₃, le_refl, true_and]
      exact huvw.le
    refine ⟨convexHull_min (sub hA) (convex_left _ _) hp, ?_, ?_⟩
    · have hs : ({T.b, T.c, T.a} : Set Point2D) = {T.a, T.b, T.c} := by
        ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      have hp' : p ∈ convexHull ℝ {T.b, T.c, T.a} := by rw [hs]; exact hp
      exact convexHull_min (sub (by rw [orient_rotate]; exact hA)) (convex_left _ _) hp'
    · have hs : ({T.c, T.a, T.b} : Set Point2D) = {T.a, T.b, T.c} := by
        ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      have hp' : p ∈ convexHull ℝ {T.c, T.a, T.b} := by rw [hs]; exact hp
      exact convexHull_min (sub (by rw [← orient_rotate]; exact hA)) (convex_left _ _) hp'
  · rintro ⟨h₁, h₂, h₃⟩
    set A := T.signedArea2
    have hA' : A ≠ 0 := hA.ne'
    have hp : p = (orient T.b T.c p / A) • T.a + (orient T.c T.a p / A) • T.b +
        (orient T.a T.b p / A) • T.c := by
      have key := T.orient_smul_sum p
      apply smul_right_injective _ hA'
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hA']
      exact key.symm
    rw [hp]
    have hsum := T.orient_sum p
    have := (convex_convexHull ℝ ({T.a, T.b, T.c} : Set Point2D)).sum_mem
      (t := Finset.univ) (w := ![orient T.b T.c p / A, orient T.c T.a p / A, orient T.a T.b p / A])
      (z := ![T.a, T.b, T.c]) ?_ ?_ ?_
    · simpa [Fin.sum_univ_three, add_assoc, toSet] using this
    · intro i _
      fin_cases i <;> simp <;> exact div_nonneg ‹_› hA.le
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp
      linarith
    · intro i _
      fin_cases i <;> simp [subset_convexHull ℝ _ (by simp : T.a ∈ ({T.a, T.b, T.c} : Set Point2D)),
        subset_convexHull ℝ _ (by simp : T.b ∈ ({T.a, T.b, T.c} : Set Point2D)),
        subset_convexHull ℝ _ (by simp : T.c ∈ ({T.a, T.b, T.c} : Set Point2D))]

/-- The same triangle, starting from the second vertex. -/
def rotate (T : Triangle) : Triangle := ⟨T.b, T.c, T.a⟩

@[simp] theorem rotate_a (T : Triangle) : T.rotate.a = T.b := rfl
@[simp] theorem rotate_b (T : Triangle) : T.rotate.b = T.c := rfl
@[simp] theorem rotate_c (T : Triangle) : T.rotate.c = T.a := rfl

/-- The closed triangle is the set its test describes. -/
theorem toSet_eq_containsTest (h : T.IsCCW) : T.toSet = {p | T.ContainsTest p} :=
  Set.ext fun p => mem_toSet_iff_containsTest h p

/-- A point in the interior of a set lying on the left of a line, or on it, is
strictly on the left. -/
theorem pos_of_mem_interior {a b p : Point2D} (hab : a ≠ b) {S : Set Point2D}
    (hS : S ⊆ {q | 0 ≤ orient a b q}) (hp : p ∈ interior S) : 0 < orient a b p := by
  have h0 : 0 ≤ orient a b p := hS (interior_subset hp)
  rcases h0.lt_or_eq with hpos | hzero
  · exact hpos
  exfalso
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  set u := b - a
  set w : Point2D := Point2D.mk (-u.y) u.x
  have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
  have hcw : 0 < cross u w := by
    have : u.x ≠ 0 ∨ u.y ≠ 0 := by
      by_contra hc
      simp only [not_or, not_not] at hc
      exact hu (Point2D.ext (by simp [hc.1]) (by simp [hc.2]))
    simp only [cross, w, x_mk, y_mk]
    rcases this with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg u.y]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg u.x]
  set t := ε / (2 * (‖w‖ + 1))
  have ht : 0 < t := by positivity
  have hq : p + (-t) • w ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg,
      Real.norm_of_nonneg ht.le]
    have : t * ‖w‖ < ε := by
      have h1 : t * ‖w‖ ≤ t * (‖w‖ + 1) := by nlinarith [norm_nonneg w]
      have h2 : t * (‖w‖ + 1) = ε / 2 := by
        simp only [t]; field_simp
      linarith
    exact this
  have := hS (hball hq)
  simp only [mem_ofPred_eq, orient_add, ← hzero, cross_smul_right] at this
  nlinarith

/-- For a counterclockwise triangle, a point is in its topological interior
exactly when it is strictly on the left of every edge. -/
theorem mem_interior_toSet_iff (h : T.IsCCW) (p : Point2D) :
    p ∈ interior T.toSet ↔ T.StrictContainsTest p := by
  have hA : 0 < orient T.a T.b T.c := h
  have hne : ∀ {u v w : Point2D}, 0 < orient u v w → u ≠ v := by
    rintro u v w huvw rfl; simp at huvw
  have sub : T.toSet ⊆ {q | T.ContainsTest q} := (toSet_eq_containsTest h).le
  constructor
  · intro hp
    refine ⟨pos_of_mem_interior (hne hA) (fun q hq => (sub hq).1) hp,
      pos_of_mem_interior (hne (show 0 < orient T.b T.c T.a by rwa [orient_rotate]))
        (fun q hq => (sub hq).2.1) hp,
      pos_of_mem_interior (hne (show 0 < orient T.c T.a T.b by rwa [orient_rotate, orient_rotate]))
        (fun q hq => (sub hq).2.2) hp⟩
  · intro hp
    have hmem : p ∈ {q | 0 < orient T.a T.b q} ∩
        ({q | 0 < orient T.b T.c q} ∩ {q | 0 < orient T.c T.a q}) := ⟨hp.1, hp.2.1, hp.2.2⟩
    refine interior_maximal ?_ ?_ hmem
    · intro q hq
      exact (mem_toSet_iff_containsTest h q).mpr ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
    · exact (isOpen_lt continuous_const (continuous_orient _ _)).inter
        ((isOpen_lt continuous_const (continuous_orient _ _)).inter
          (isOpen_lt continuous_const (continuous_orient _ _)))

end Triangle

end LeapsInBounds.Proofs.HeilbronnHull
end

-- From LeanComputationalGeometry/Extremal/Area.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull

open MeasureTheory Set Point2D

/-- The closed unit square `[0, 1]²`. -/
def unitSquareSet : Set Point2D := {p | 0 ≤ p.x ∧ p.x ≤ 1 ∧ 0 ≤ p.y ∧ p.y ≤ 1}

theorem volume_unitSquareSet : volume unitSquareSet = 1 := by
  have : unitSquareSet = (WithLp.ofLp) ⁻¹' (Icc (0 : Fin 2 → ℝ) 1) := by
    ext p
    simp only [unitSquareSet, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Point2D.x, Point2D.y, Pi.zero_apply, Pi.one_apply]
    tauto
  rw [this, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

/-- The standard triangle `(0, 0), (1, 0), (0, 1)`. -/
noncomputable def stdTriangle : Triangle := ⟨0, mk 1 0, mk 0 1⟩

theorem stdTriangle_isCCW : stdTriangle.IsCCW := by
  simp [Triangle.IsCCW, Triangle.signedArea2, stdTriangle, orient_def]

theorem stdTriangle_toSet :
    stdTriangle.toSet = {p : Point2D | 0 ≤ p.x ∧ 0 ≤ p.y ∧ p.x + p.y ≤ 1} := by
  rw [Triangle.toSet_eq_containsTest stdTriangle_isCCW]
  ext p
  simp only [Triangle.ContainsTest, stdTriangle, orient_def, mem_ofPred_eq, x_mk, y_mk, x_zero,
    y_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The half turn about `(1/2, 1/2)`. -/
noncomputable def halfTurn (p : Point2D) : Point2D := mk 1 1 - p

theorem volume_image_halfTurn (s : Set Point2D) : volume (halfTurn '' s) = volume s := by
  have h1 : halfTurn '' s =
      (fun q => mk 1 1 + q) '' (((-1 : ℝ) • LinearMap.id : Point2D →ₗ[ℝ] Point2D) '' s) := by
    rw [image_image]
    refine image_congr fun p _ => ?_
    simp [halfTurn, sub_eq_add_neg]
  rw [h1, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  simp

/-- The diagonal `x + y = 1` has measure zero. -/
theorem volume_antidiagonal : volume {p : Point2D | p.x + p.y = 1} = 0 := by
  refine measure_mono_null (t := (line[ℝ, mk 1 0, mk 0 1] : Set Point2D)) ?_
    (Measure.addHaar_affineSubspace _ _ ?_)
  · intro p hp
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨p.y, ?_⟩
    ext <;> simp [AffineMap.lineMap_apply_module]
    linarith [show p.x + p.y = 1 from hp]
  · intro htop
    have : (0 : Point2D) ∈ line[ℝ, mk 1 0, mk 0 1] := by rw [htop]; trivial
    obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp this
    have hx := congrArg Point2D.x hr
    have hy := congrArg Point2D.y hr
    simp [AffineMap.lineMap_apply_module] at hx hy
    linarith

theorem volume_stdTriangle : volume stdTriangle.toSet = 1 / 2 := by
  set S := stdTriangle.toSet
  have hS : MeasurableSet (halfTurn '' S) := by
    have : halfTurn '' S = {p : Point2D | p.x ≤ 1 ∧ p.y ≤ 1 ∧ 1 ≤ p.x + p.y} := by
      ext p
      simp only [S, stdTriangle_toSet, mem_image, mem_ofPred_eq, halfTurn]
      constructor
      · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩; simp; refine ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨mk 1 1 - p, by simp; refine ⟨by linarith, by linarith, by linarith⟩, by simp⟩
    rw [this]
    exact (measurableSet_le continuous_x.measurable measurable_const).inter
      ((measurableSet_le continuous_y.measurable measurable_const).inter
        (measurableSet_le measurable_const (continuous_x.add continuous_y).measurable))
  have hunion : S ∪ halfTurn '' S = unitSquareSet := by
    ext p
    simp only [S, stdTriangle_toSet, mem_union, mem_image, mem_ofPred_eq, halfTurn, unitSquareSet]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨q, ⟨h1, h2, h3⟩, rfl⟩)
      · refine ⟨h1, by linarith, h2, by linarith⟩
      · simp; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases h : p.x + p.y ≤ 1
      · exact Or.inl ⟨h1, h3, h⟩
      · exact Or.inr ⟨mk 1 1 - p, by simp; refine ⟨by linarith, by linarith, by linarith⟩, by simp⟩
  have hinter : S ∩ halfTurn '' S ⊆ {p : Point2D | p.x + p.y = 1} := by
    rintro p ⟨hp, q, hq, rfl⟩
    simp only [S, stdTriangle_toSet, mem_ofPred_eq, halfTurn] at hp hq ⊢
    simp at hp ⊢
    linarith [hq.2.2, hp.2.2]
  have key := measure_union_add_inter (μ := volume) S hS
  rw [hunion, volume_unitSquareSet, measure_mono_null hinter volume_antidiagonal, add_zero,
    volume_image_halfTurn] at key
  -- 1 = 2 · volume S
  have hfin : volume S ≠ ⊤ := by
    intro h; rw [h] at key; simp at key
  rw [← ENNReal.ofReal_toReal hfin] at key ⊢
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at key
  have : (volume S).toReal = 1 / 2 := by
    have := congrArg ENNReal.toReal key
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  rw [this, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- The linear map `p ↦ p.x • u + p.y • v`, sending `(1, 0)` to `u` and `(0, 1)` to `v`. -/
noncomputable def pairLin (u v : Point2D) : Point2D →ₗ[ℝ] Point2D where
  toFun p := p.x • u + p.y • v
  map_add' p q := by simp [add_smul]; abel
  map_smul' c p := by simp [smul_add, smul_smul]

@[simp] theorem pairLin_apply (u v p : Point2D) : pairLin u v p = p.x • u + p.y • v := rfl

theorem det_pairLin (u v : Point2D) : LinearMap.det (pairLin u v) = cross u v := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, pairLin, cross, Point2D.x, Point2D.y]
  ring

/-- **The area of a triangle is its Lebesgue measure**, `|orient a b c| / 2`. -/
theorem volume_toSet (T : Triangle) :
    volume T.toSet = ENNReal.ofReal (|T.signedArea2| / 2) := by
  let L := pairLin (T.b - T.a) (T.c - T.a)
  have himg : T.toSet = (fun q => T.a + q) '' (L '' stdTriangle.toSet) := by
    let f : Point2D →ᵃ[ℝ] Point2D := L.toAffineMap + AffineMap.const ℝ Point2D T.a
    have hf : ∀ q, f q = T.a + L q := fun q => by simp [f, add_comm]
    have : (fun q => T.a + q) '' (L '' stdTriangle.toSet) = f '' stdTriangle.toSet := by
      rw [image_image]; exact image_congr fun q _ => (hf q).symm
    rw [this, Triangle.toSet, Triangle.toSet, AffineMap.image_convexHull]
    congr 1
    simp only [stdTriangle, image_insert_eq, image_singleton, hf]
    simp [L]
  rw [himg, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, det_pairLin,
    volume_stdTriangle, Triangle.signedArea2, orient]
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, one_div, div_eq_mul_inv]

/-- A convex set has the measure of its interior: its frontier is null. -/
theorem volume_interior_of_convex {s : Set Point2D} (hs : Convex ℝ s) :
    volume (interior s) = volume s := by
  refine le_antisymm (measure_mono interior_subset) ?_
  calc volume s ≤ volume (interior s ∪ frontier s) :=
        measure_mono fun p hp => by
          by_cases hi : p ∈ interior s
          · exact Or.inl hi
          · exact Or.inr ⟨subset_closure hp, hi⟩
    _ ≤ volume (interior s) + volume (frontier s) := measure_union_le _ _
    _ = volume (interior s) := by rw [hs.addHaar_frontier (μ := volume), add_zero]

/-- **Area additivity.** Triangles contained in `K` with pairwise disjoint
interiors have total area at most the measure of `K`. Boundaries may be
shared, and degenerate triangles (area 0) are allowed. -/
theorem sum_volume_le {ι : Type*} (s : Finset ι) (T : ι → Triangle) {K : Set Point2D}
    (hK : ∀ i ∈ s, (T i).toSet ⊆ K)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => interior (T i).toSet) :
    ∑ i ∈ s, volume (T i).toSet ≤ volume K := by
  have hconv : ∀ i, Convex ℝ (T i).toSet := fun i => convex_convexHull ℝ _
  calc ∑ i ∈ s, volume (T i).toSet = ∑ i ∈ s, volume (interior (T i).toSet) :=
        Finset.sum_congr rfl fun i _ => (volume_interior_of_convex (hconv i)).symm
    _ = volume (⋃ i ∈ s, interior (T i).toSet) :=
        (measure_biUnion_finset hdisj fun i _ => isOpen_interior.measurableSet).symm
    _ ≤ volume K := measure_mono (iUnion₂_subset fun i hi => interior_subset.trans (hK i hi))

/-- The same in real numbers: the areas `|signedArea2| / 2` add up to at most
the measure of `K`, when that is finite. -/
theorem sum_area_le {ι : Type*} (s : Finset ι) (T : ι → Triangle) {K : Set Point2D}
    (hfin : volume K ≠ ⊤) (hK : ∀ i ∈ s, (T i).toSet ⊆ K)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => interior (T i).toSet) :
    ∑ i ∈ s, |(T i).signedArea2| / 2 ≤ (volume K).toReal := by
  have h := sum_volume_le s T hK hdisj
  simp_rw [volume_toSet] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h

/-- **Averaging.** Among `m ≥ 1` triangles in `K` with disjoint interiors, one
has area at most `volume K / m`. -/
theorem exists_area_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (T : ι → Triangle)
    {K : Set Point2D} (hfin : volume K ≠ ⊤) (hK : ∀ i ∈ s, (T i).toSet ⊆ K)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => interior (T i).toSet) :
    ∃ i ∈ s, |(T i).signedArea2| / 2 ≤ (volume K).toReal / s.card := by
  have h := sum_area_le s T hfin hK hdisj
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  by_contra! hlt
  have : (volume K).toReal < ∑ i ∈ s, |(T i).signedArea2| / 2 := by
    calc (volume K).toReal = ∑ _i ∈ s, (volume K).toReal / s.card := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp
      _ < ∑ i ∈ s, |(T i).signedArea2| / 2 := Finset.sum_lt_sum_of_nonempty hs hlt
  linarith

end LeapsInBounds.Proofs.HeilbronnHull
end

-- From LeanComputationalGeometry/Extremal/Fan.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull

open MeasureTheory Set Point2D

/-- `q` is to the right of `P`, or straight above it: lexicographically after. -/
def LexAfter (P q : Point2D) : Prop := P.x < q.x ∨ (P.x = q.x ∧ P.y < q.y)

/-- The orientation order around `P` is transitive on the half-plane `LexAfter P`. -/
theorem orient_trans {P u v w : Point2D} (hu : LexAfter P u) (hv : LexAfter P v) (hw : LexAfter P w)
    (h₁ : 0 < orient P u v) (h₂ : 0 < orient P v w) : 0 < orient P u w := by
  simp only [orient_def] at *
  set ux := u.x - P.x; set uy := u.y - P.y
  set vx := v.x - P.x; set vy := v.y - P.y
  set wx := w.x - P.x; set wy := w.y - P.y
  have hux : 0 ≤ ux := by rcases hu with h | h <;> [linarith; linarith [h.1]]
  have hwx : 0 ≤ wx := by rcases hw with h | h <;> [linarith; linarith [h.1]]
  have hvx : 0 < vx := by
    rcases hv with h | ⟨h, hy⟩
    · linarith
    · exfalso
      have : vx = 0 := by simp [vx, h]
      have hvy : 0 < vy := by simp only [vy]; linarith
      rw [this] at h₂
      nlinarith
  have key : (ux * wy - uy * wx) * vx = (vx * wy - vy * wx) * ux + (ux * vy - uy * vx) * wx := by
    ring
  by_contra hle
  push Not at hle
  have h0 : (vx * wy - vy * wx) * ux + (ux * vy - uy * vx) * wx ≤ 0 := by
    rw [← key]; exact mul_nonpos_of_nonpos_of_nonneg hle hvx.le
  have hu0 : ux = 0 := by nlinarith [mul_nonneg h₂.le hux, mul_nonneg h₁.le hwx]
  have hw0 : wx = 0 := by nlinarith [mul_nonneg h₂.le hux, mul_nonneg h₁.le hwx]
  have huy : 0 < uy := by
    rcases hu with h | ⟨h, hy⟩
    · simp only [ux] at hu0; linarith
    · simp only [uy]; linarith
  rw [hu0] at h₁
  nlinarith

/-- A point strictly between two rays of `LexAfter P` in the orientation order is in
`LexAfter P` too. -/
theorem lexAfter_of_between {P u v w : Point2D} (hu : LexAfter P u) (hw : LexAfter P w)
    (huw : 0 < orient P u w) (h₁ : 0 < orient P u v) (h₂ : 0 < orient P v w) : LexAfter P v := by
  simp only [orient_def] at *
  set ux := u.x - P.x; set uy := u.y - P.y
  set vx := v.x - P.x; set vy := v.y - P.y
  set wx := w.x - P.x; set wy := w.y - P.y
  have hux : 0 ≤ ux := by rcases hu with h | h <;> [linarith; linarith [h.1]]
  have hwx : 0 ≤ wx := by rcases hw with h | h <;> [linarith; linarith [h.1]]
  have key : (ux * wy - uy * wx) * vx = (vx * wy - vy * wx) * ux + (ux * vy - uy * vx) * wx := by
    ring
  left
  by_contra hle
  push Not at hle
  have hvx : vx ≤ 0 := by simp only [vx]; linarith
  have h0 : (vx * wy - vy * wx) * ux + (ux * vy - uy * vx) * wx ≤ 0 := by
    rw [← key]; exact mul_nonpos_of_nonneg_of_nonpos huw.le hvx
  have hu0 : ux = 0 := by nlinarith [mul_nonneg h₂.le hux, mul_nonneg h₁.le hwx]
  have hw0 : wx = 0 := by nlinarith [mul_nonneg h₂.le hux, mul_nonneg h₁.le hwx]
  rw [hu0, hw0] at huw
  simp at huw

/-- No three of the points are on a line. -/
def NoThreeCollinear {n : ℕ} (x : Fin n → Point2D) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (x i) (x j) (x k) ≠ 0

/-- Some point is lexicographically first: every other point is in its
half-plane `LexAfter`. -/
theorem exists_lexMin {n : ℕ} (hn : 0 < n) (x : Fin n → Point2D) :
    ∃ i, ∀ j, x j ≠ x i → LexAfter (x i) (x j) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => toLex ((x j).x, (x j).y)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i, fun j hj => ?_⟩
  have hle := hi j (Finset.mem_univ _)
  have hne : toLex ((x i).x, (x i).y) ≠ toLex ((x j).x, (x j).y) := by
    intro h
    apply hj
    simp only [toLex_inj, Prod.mk.injEq] at h
    exact (Point2D.ext h.1 h.2).symm
  have hlt := lt_of_le_of_ne hle hne
  rw [Prod.Lex.toLex_lt_toLex] at hlt
  exact hlt

theorem distinct_of_noThree {n : ℕ} {x : Fin n → Point2D} (hx : NoThreeCollinear x) (hn : 3 ≤ n)
    {j k : Fin n} (hjk : j ≠ k) : x j ≠ x k := by
  intro h
  obtain ⟨l, hlj, hlk⟩ : ∃ l : Fin n, l ≠ j ∧ l ≠ k := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (Fin n)) ⊆ {j, k} := fun l _ => by
      by_cases hl : l = j
      · simp [hl]
      · simp [hcon l hl]
    have := Finset.card_le_card this
    simp at this
    have := Finset.card_le_two (a := j) (b := k)
    omega
  apply hx j k l hjk hlj.symm hlk.symm
  rw [h]; simp

/-- The triangle on three indexed points. -/
noncomputable def triOf {n : ℕ} (x : Fin n → Point2D) (t : Fin n × Fin n × Fin n) : Triangle :=
  ⟨x t.1, x t.2.1, x t.2.2⟩

section Fan

variable {n : ℕ} (x : Fin n → Point2D) (i₀ : Fin n)

/-- The angular rank of `j` around `x i₀`: how many others come before it. -/
noncomputable def angRank (j : Fin n) : ℕ :=
  ((Finset.univ.erase i₀).filter fun k => 0 < orient (x i₀) (x k) (x j)).card

variable {x i₀}

theorem angRank_lt_angRank (hx : NoThreeCollinear x) (hP : ∀ j, x j ≠ x i₀ → LexAfter (x i₀) (x j))
    (hn : 3 ≤ n) {j k : Fin n} (hj : j ≠ i₀) (hk : k ≠ i₀) (h : 0 < orient (x i₀) (x j) (x k)) :
    angRank x i₀ j < angRank x i₀ k := by
  have inH : ∀ {m}, m ≠ i₀ → LexAfter (x i₀) (x m) := fun hm => hP _ (distinct_of_noThree hx hn hm)
  apply Finset.card_lt_card
  refine ⟨fun m hm => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
    exact ⟨hm.1, orient_trans (inH hm.1) (inH hj) (inH hk) hm.2 h⟩
  · have : j ∈ (Finset.univ.erase i₀).filter fun m => 0 < orient (x i₀) (x m) (x j) :=
      hsub (by simp [hj, h])
    simp at this

theorem angRank_lt (hn : 3 ≤ n) {j : Fin n} (hj : j ≠ i₀) : angRank x i₀ j < n - 1 := by
  have : (Finset.univ.erase i₀).filter (fun k => 0 < orient (x i₀) (x k) (x j)) ⊆
      (Finset.univ.erase i₀).erase j := fun k hk => by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    exact ⟨fun hkj => by subst hkj; simp at hk, hk.1⟩
  have h2 := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (by simp [hj]), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at h2
  unfold angRank
  omega

end Fan

/-- **Angular order.** For `n ≥ 3` points with no three on a line there is a
point `x i₀` with all others in its half-plane, and an enumeration `q` of the
others in strictly increasing orientation order around it. -/
theorem exists_angular_order {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    ∃ (i₀ : Fin n) (q : ℕ → Fin n), (∀ {m}, m ≠ i₀ → LexAfter (x i₀) (x m)) ∧
      (∀ {a}, a < n - 1 → q a ≠ i₀) ∧
      (∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b))) := by
  obtain ⟨i₀, hP⟩ := exists_lexMin (by omega) x
  have inH : ∀ {m}, m ≠ i₀ → LexAfter (x i₀) (x m) := fun hm => hP _ (distinct_of_noThree hx hn hm)
  set S := Finset.univ.erase i₀ with hS
  have flip : ∀ {j k : Fin n}, orient (x i₀) (x j) (x k) < 0 → 0 < orient (x i₀) (x k) (x j) :=
    fun h => by rw [orient_swap₂₃]; linarith
  have hinj : Set.InjOn (angRank x i₀) S := by
    intro j hj k hk h
    by_contra hne
    have hj' : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hk' : k ≠ i₀ := (Finset.mem_erase.mp hk).1
    rcases lt_or_gt_of_ne (hx i₀ j k (Ne.symm hj') (Ne.symm hk') hne) with h1 | h1
    · have := angRank_lt_angRank hx hP hn hk' hj' (flip h1); omega
    · have := angRank_lt_angRank hx hP hn hj' hk' h1; omega
  have hsurj : ∀ r < n - 1, ∃ j ∈ S, angRank x i₀ j = r := by
    have := Finset.surj_on_of_inj_on_of_card_le (s := S) (t := Finset.range (n - 1))
      (fun j _ => angRank x i₀ j)
      (fun j hj => Finset.mem_range.mpr (angRank_lt hn (Finset.mem_erase.mp hj).1))
      (fun j k hj hk h => hinj hj hk h) (by simp [hS, Finset.card_erase_of_mem])
    intro r hr
    obtain ⟨j, hj, h⟩ := this r (Finset.mem_range.mpr hr)
    exact ⟨j, hj, h.symm⟩
  have : Nonempty (Fin n) := ⟨i₀⟩
  choose! q hqS hqr using hsurj
  have hq0 : ∀ {a}, a < n - 1 → q a ≠ i₀ := fun h => (Finset.mem_erase.mp (hqS _ h)).1
  have hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)) := by
    intro a b hab hb
    have hne : q a ≠ q b := fun h => by
      have h1 := hqr a (by omega); have h2 := hqr b hb; rw [h] at h1; omega
    rcases lt_or_gt_of_ne (hx i₀ (q a) (q b) (Ne.symm (hq0 (by omega))) (Ne.symm (hq0 hb)) hne)
      with h1 | h1
    · have := angRank_lt_angRank hx hP hn (hq0 hb) (hq0 (by omega)) (flip h1)
      rw [hqr a (by omega), hqr b hb] at this; omega
    · exact h1
  exact ⟨i₀, q, inH, hq0, hord⟩

/-- Points enumerated in angular order around `x i₀` that turn left at every
consecutive triple: the vertices of a convex polygon, in order. -/
def ConvexChain {n : ℕ} (x : Fin n → Point2D) : Prop :=
  ∃ (i₀ : Fin n) (q : ℕ → Fin n), (∀ {a}, a < n - 1 → q a ≠ i₀) ∧
    (∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b))) ∧
    (∀ a, a + 2 < n - 1 → 0 < orient (x (q a)) (x (q (a + 1))) (x (q (a + 2))))

end LeapsInBounds.Proofs.HeilbronnHull
end

-- From LeanComputationalGeometry/Extremal/Ear.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull

open Point2D Finset

/-- The L1 length of a vector. -/
def l1 (u : Point2D) : ℝ := |u.x| + |u.y|

theorem l1_nonneg (u : Point2D) : 0 ≤ l1 u := by unfold l1; positivity

theorem abs_cross_le_l1 (u v : Point2D) : |cross u v| ≤ l1 u * l1 v := by
  unfold cross l1
  calc |u.x * v.y - u.y * v.x| ≤ |u.x * v.y| + |u.y * v.x| := abs_sub _ _
    _ = |u.x| * |v.y| + |u.y| * |v.x| := by rw [abs_mul, abs_mul]
    _ ≤ (|u.x| + |u.y|) * (|v.x| + |v.y|) := by
        nlinarith [abs_nonneg u.x, abs_nonneg u.y, abs_nonneg v.x, abs_nonneg v.y]

/-- **A small ear.** A closed polygon with `n ≥ 1` vertices and L1 perimeter at
most `L` has three consecutive vertices spanning area at most `L² / (2 n²)`. -/
theorem exists_small_ear {n : ℕ} [NeZero n] (v : Fin n → Point2D) {L : ℝ}
    (hL : ∑ i, l1 (v (i + 1) - v i) ≤ L) :
    ∃ i : Fin n, |orient (v i) (v (i + 1)) (v (i + 1 + 1))| / 2 ≤ L ^ 2 / (2 * n ^ 2) := by
  set ℓ : Fin n → ℝ := fun i => l1 (v (i + 1) - v i)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  -- the pair sums add up to twice the perimeter
  have hsum : ∑ i, (ℓ i + ℓ (i + 1)) ≤ 2 * L := by
    rw [sum_add_distrib]
    have : ∑ i, ℓ (i + 1) = ∑ i, ℓ i :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
    rw [this]; linarith
  -- some pair sum is at most the average
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin n)), ℓ i + ℓ (i + 1) ≤ 2 * L / n := by
    by_contra hcon
    push Not at hcon
    have : ∑ _i : Fin n, 2 * L / n < ∑ i, (ℓ i + ℓ (i + 1)) :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => hcon i (mem_univ _)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    field_simp at this
    linarith
  refine ⟨i, ?_⟩
  have hcross : orient (v i) (v (i + 1)) (v (i + 1 + 1)) =
      cross (v (i + 1) - v i) (v (i + 1 + 1) - v (i + 1)) := by
    simp only [orient_def, cross, x_sub, y_sub]; ring
  have h1 : |orient (v i) (v (i + 1)) (v (i + 1 + 1))| ≤ ℓ i * ℓ (i + 1) := by
    rw [hcross]; exact abs_cross_le_l1 _ _
  have h2 : ℓ i * ℓ (i + 1) ≤ ((ℓ i + ℓ (i + 1)) / 2) ^ 2 := by
    nlinarith [sq_nonneg (ℓ i - ℓ (i + 1))]
  have hpos : 0 ≤ ℓ i + ℓ (i + 1) := add_nonneg (l1_nonneg _) (l1_nonneg _)
  have h3 : ((ℓ i + ℓ (i + 1)) / 2) ^ 2 ≤ (L / n) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ two_pos]
    calc ℓ i + ℓ (i + 1) ≤ 2 * L / n := hi
      _ = L / n * 2 := by ring
  calc |orient (v i) (v (i + 1)) (v (i + 1 + 1))| / 2 ≤ (L / n) ^ 2 / 2 := by linarith
    _ = L ^ 2 / (2 * n ^ 2) := by field_simp

end LeapsInBounds.Proofs.HeilbronnHull
end

-- From LeanComputationalGeometry/Extremal/ConvexPolygon.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull

open Point2D

/-- **Four points in angular order.** Around a base point `O`, if `a, b, c, d`
come in this angular order and `a b c`, `b c d` turn left, so do `a b d` and
`a c d`. -/
theorem four_convex {O a b c d : Point2D} (hab : 0 < orient O a b) (hac : 0 < orient O a c)
    (hbc : 0 < orient O b c) (hbd : 0 < orient O b d) (hcd : 0 < orient O c d)
    (h₁ : 0 < orient a b c) (h₂ : 0 < orient b c d) :
    0 < orient a b d ∧ 0 < orient a c d := by
  have i1 : orient O b c * orient a b d = orient O a b * orient b c d + orient O b d * orient a b c := by
    simp only [orient_def]; ring
  have i2 : orient O b c * orient a c d = orient O c d * orient a b c + orient O a c * orient b c d := by
    simp only [orient_def]; ring
  refine ⟨pos_of_mul_pos_right (by rw [i1]; positivity) hbc.le,
    pos_of_mul_pos_right (by rw [i2]; positivity) hbc.le⟩

/-- **Local to global convexity.** Points in angular order around `O` that turn
left at every consecutive triple turn left at every triple in order. -/
theorem chain_convex {O : Point2D} {m : ℕ} (Q : ℕ → Point2D)
    (hang : ∀ a b, a < b → b < m → 0 < orient O (Q a) (Q b))
    (hloc : ∀ a, a + 2 < m → 0 < orient (Q a) (Q (a + 1)) (Q (a + 2))) :
    ∀ k l r, k < l → l < r → r < m → 0 < orient (Q k) (Q l) (Q r) := by
  suffices h : ∀ g, ∀ k l r, r - k ≤ g → k < l → l < r → r < m → 0 < orient (Q k) (Q l) (Q r) from
    fun k l r h1 h2 h3 => h _ k l r le_rfl h1 h2 h3
  intro g
  induction g with
  | zero => intro k l r hg h1 h2 _; omega
  | succ g ih =>
    intro k l r hg hkl hlr hr
    rcases Nat.lt_or_ge (r - k) 3 with h3 | h3
    · have hl : l = k + 1 := by omega
      have hr' : r = k + 2 := by omega
      subst hl hr'
      exact hloc k hr
    · rcases Nat.lt_or_ge l (r - 1) with hl | hl
      · -- a = k, b = l, c = r - 1, d = r: get orient k l r
        have := four_convex (O := O) (hang k l hkl (by omega)) (hang k (r - 1) (by omega) (by omega))
          (hang l (r - 1) hl (by omega)) (hang l r hlr hr) (hang (r - 1) r (by omega) hr)
          (ih k l (r - 1) (by omega) hkl hl (by omega)) (ih l (r - 1) r (by omega) hl (by omega) hr)
        exact this.1
      · -- l = r - 1: a = k, b = k + 1, c = r - 1, d = r: get orient k (r - 1) r
        have hl' : l = r - 1 := by omega
        subst hl'
        exact (four_convex (O := O) (hang k (k + 1) (by omega) (by omega))
          (hang k (r - 1) (by omega) (by omega)) (hang (k + 1) (r - 1) (by omega) (by omega))
          (hang (k + 1) r (by omega) hr) (hang (r - 1) r (by omega) hr)
          (ih k (k + 1) (r - 1) (by omega) (by omega) (by omega) (by omega))
          (ih (k + 1) (r - 1) r (by omega) (by omega) (by omega) hr)).2

/-- The linear functional `p ↦ α x + β y`. -/
def lf (α β : ℝ) (p : Point2D) : ℝ := α * p.x + β * p.y

/-- **No strict valley.** Around a base point `O` at which the functional `f`
is smallest, a point `b` between `a` and `c` in angular order, with `a b c`
turning left, has `f b ≥ min (f a) (f c)`. -/
theorem no_valley {O a b c : Point2D} (α β : ℝ) (hab : 0 < orient O a b) (hbc : 0 < orient O b c)
    (hac : 0 < orient O a c) (habc : 0 < orient a b c) (ha : lf α β O ≤ lf α β a)
    (hc : lf α β O ≤ lf α β c) : min (lf α β a) (lf α β c) ≤ lf α β b := by
  have hcomb : orient O a c * (lf α β b - lf α β O) =
      orient O b c * (lf α β a - lf α β O) + orient O a b * (lf α β c - lf α β O) := by
    simp only [lf, orient_def]; ring
  have hsum : orient a b c = orient O a b + orient O b c - orient O a c := by
    simp only [orient_def]; ring
  set m := min (lf α β a) (lf α β c) - lf α β O
  have hm : 0 ≤ m := by simp only [m]; exact sub_nonneg.mpr (le_min ha hc)
  have hma : m ≤ lf α β a - lf α β O := by simp only [m]; linarith [min_le_left (lf α β a) (lf α β c)]
  have hmc : m ≤ lf α β c - lf α β O := by simp only [m]; linarith [min_le_right (lf α β a) (lf α β c)]
  have : orient O a c * m ≤ orient O a c * (lf α β b - lf α β O) := by
    rw [hcomb]
    nlinarith [mul_le_mul_of_nonneg_left hma hbc.le, mul_le_mul_of_nonneg_left hmc hab.le]
  have := le_of_mul_le_mul_left this hac
  simp only [m] at this
  linarith

/-- **Total variation of a unimodal cycle.** A sequence `w 0, …, w n` with
`w n = w 0` the least value, and no strict valley among `w 1, …, w (n - 1)`,
goes up once and down once: its total variation is twice its range. -/
theorem sum_abs_sub_of_no_valley {n : ℕ} (w : ℕ → ℝ) (hn : 0 < n) (hwn : w n = w 0)
    (hmin : ∀ i, i < n → w 0 ≤ w i)
    (hv : ∀ a b c, 1 ≤ a → a < b → b < c → c < n → min (w a) (w c) ≤ w b) :
    ∃ M, M < n ∧ (∀ i, i < n → w i ≤ w M) ∧
      ∑ i ∈ Finset.range n, |w (i + 1) - w i| = 2 * (w M - w 0) := by
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (Finset.range n) w ⟨0, Finset.mem_range.mpr hn⟩
  rw [Finset.mem_range] at hM
  have hmax' : ∀ i, i < n → w i ≤ w M := fun i hi => hmax i (Finset.mem_range.mpr hi)
  refine ⟨M, hM, hmax', ?_⟩
  -- up to `M`, then down
  have up : ∀ i, i < M → w i ≤ w (i + 1) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hmin 1 (by omega)
    · rcases Nat.lt_or_ge (i + 1) M with h | h
      · have := hv i (i + 1) M hi0 (by omega) h hM
        rwa [min_eq_left (hmax' i (by omega))] at this
      · have : i + 1 = M := by omega
        rw [this]; exact hmax' i (by omega)
  have down : ∀ i, M ≤ i → i < n → w (i + 1) ≤ w i := by
    intro i hi hin
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact hmax' (M + 1) h
      · rcases Nat.eq_zero_or_pos M with hM0 | hM0
        · -- `w 0` is the largest value: the sequence is constant
          have := hmax' (i + 1) h
          rw [hM0] at this
          linarith [hmin i hin]
        · have := hv M i (i + 1) hM0 hlt (by omega) h
          rwa [min_eq_right (hmax' (i + 1) h)] at this
    · have : i + 1 = n := by omega
      rw [this, hwn]; exact hmin i hin
  rw [← Finset.sum_range_add_sum_Ico _ hM.le]
  have h1 : ∑ i ∈ Finset.range M, |w (i + 1) - w i| = ∑ i ∈ Finset.range M, (w (i + 1) - w i) :=
    Finset.sum_congr rfl fun i hi => abs_of_nonneg (by linarith [up i (Finset.mem_range.mp hi)])
  have h2 : ∑ i ∈ Finset.Ico M n, |w (i + 1) - w i| = ∑ i ∈ Finset.Ico M n, (w i - w (i + 1)) :=
    Finset.sum_congr rfl fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      rw [abs_of_nonpos (by linarith [down i hi1 hi2])]; ring
  rw [h1, h2, Finset.sum_range_sub (fun i => w i), Finset.sum_Ico_eq_sum_range]
  have h3 : ∑ k ∈ Finset.range (n - M), (w (M + k) - w (M + k + 1)) = w M - w n := by
    have := Finset.sum_range_sub' (fun k => w (M + k)) (n - M)
    simpa [show M + (n - M) = n by omega, add_assoc] using this
  rw [h3, hwn]; ring

/-- The vertices of a strictly convex polygon in counterclockwise order: every
three, in index order, turn left. -/
def StrictlyConvexSeq {n : ℕ} (V : Fin n → Point2D) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → 0 < orient (V i) (V j) (V k)

/-- The sequence started at index `s`, read cyclically, as a function on `ℕ`. -/
def rotSeq {n : ℕ} (V : Fin n → Point2D) (s : Fin n) (i : ℕ) : Point2D :=
  V ⟨(i + s) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by subst h; exact s.elim0))⟩

/-- Starting a strictly convex polygon at another vertex keeps it strictly convex. -/
theorem rotSeq_convex {n : ℕ} {V : Fin n → Point2D} (hV : StrictlyConvexSeq V) (s : Fin n)
    {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < n) :
    0 < orient (rotSeq V s a) (rotSeq V s b) (rotSeq V s c) := by
  have hs := s.isLt
  have key : ∀ (A B C : Fin n), A < B → B < C → 0 < orient (V A) (V B) (V C) := hV
  unfold rotSeq
  by_cases h3 : c + s < n
  · simp only [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (show b + s < n by omega),
      Nat.mod_eq_of_lt (show a + s < n by omega)]
    exact key _ _ _ (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
  by_cases h2 : b + s < n
  · have ec : (c + s) % n = c + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [ec, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (show a + s < n by omega)]
    rw [orient_rotate]
    exact key _ _ _ (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
  by_cases h1 : a + s < n
  · have ec : (c + s) % n = c + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have eb : (b + s) % n = b + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [ec, eb, Nat.mod_eq_of_lt h1]
    rw [← orient_rotate]
    exact key _ _ _ (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
  · have ec : (c + s) % n = c + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have eb : (b + s) % n = b + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have ea : (a + s) % n = a + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [ec, eb, ea]
    exact key _ _ _ (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)

/-- **Monotone chains.** Along a strictly convex polygon (`n ≥ 3`), every linear
functional `f = α x + β y` goes up once and down once: its total variation
around the polygon is twice its range, `2 (max f − min f)`. Ties (vertical or
horizontal edges, several extreme vertices) are allowed. -/
theorem sum_abs_lf_eq {n : ℕ} [NeZero n] {V : Fin n → Point2D} (hn : 3 ≤ n)
    (hV : StrictlyConvexSeq V) (α β : ℝ) :
    ∃ s M : Fin n, (∀ i, lf α β (V s) ≤ lf α β (V i) ∧ lf α β (V i) ≤ lf α β (V M)) ∧
      ∑ i, |lf α β (V (i + 1)) - lf α β (V i)| = 2 * (lf α β (V M) - lf α β (V s)) := by
  obtain ⟨s, -, hs⟩ := Finset.exists_min_image Finset.univ (fun i => lf α β (V i)) Finset.univ_nonempty
  set W := rotSeq V s
  set w : ℕ → ℝ := fun i => lf α β (W i)
  have hpos : 0 < n := by omega
  have hsl := s.isLt
  have hW0 : W 0 = V s := by simp [W, rotSeq, Nat.mod_eq_of_lt hsl]
  have hWn : W n = V s := by
    simp only [W, rotSeq]; congr 1; ext; simp [Nat.add_mod_left, Nat.mod_eq_of_lt hsl]
  -- every vertex is some `W j`
  have hsurj : ∀ i : Fin n, ∃ j, j < n ∧ W j = V i := by
    intro i
    refine ⟨(i + n - s) % n, Nat.mod_lt _ hpos, ?_⟩
    simp only [W, rotSeq]; congr 1; ext
    simp only
    rw [Nat.mod_add_mod, show i + n - s + s = i + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  have hmin : ∀ i, i < n → w 0 ≤ w i := fun i hi => by
    simp only [w, hW0]; exact hs _ (Finset.mem_univ _)
  have hv : ∀ a b c, 1 ≤ a → a < b → b < c → c < n → min (w a) (w c) ≤ w b := by
    intro a b c ha hab hbc hc
    exact no_valley α β (O := W 0) (rotSeq_convex hV s (show 0 < a by omega) hab (by omega))
      (rotSeq_convex hV s (show 0 < b by omega) hbc hc)
      (rotSeq_convex hV s (show 0 < a by omega) (hab.trans hbc) hc)
      (rotSeq_convex hV s hab hbc hc) (hmin a (by omega)) (hmin c hc)
  obtain ⟨M, hM, hmax, hsum⟩ := sum_abs_sub_of_no_valley w hpos (by simp [w, hW0, hWn]) hmin hv
  refine ⟨s, ⟨(M + s) % n, Nat.mod_lt _ hpos⟩, fun i => ⟨hs i (Finset.mem_univ _), ?_⟩, ?_⟩
  · obtain ⟨j, hj, hji⟩ := hsurj i
    have := hmax j hj
    simp only [w, ← hji] at this ⊢
    exact this
  · have hre : ∑ i ∈ Finset.range n, |w (i + 1) - w i| =
        ∑ i : Fin n, |lf α β (V (i + s + 1)) - lf α β (V (i + s))| := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => |w (i + 1) - w i|)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : (⟨((i : ℕ) + 1 + s) % n, Nat.mod_lt _ hpos⟩ : Fin n) = i + s + 1 := by
        ext
        rw [Fin.val_add, Fin.val_add, Fin.val_one', ← Nat.add_mod,
          show (i : ℕ) + 1 + s = i + s + 1 by ring]
      have e0 : (⟨((i : ℕ) + s) % n, Nat.mod_lt _ hpos⟩ : Fin n) = i + s := by
        ext; rw [Fin.val_add]
      simp only [w, W, rotSeq, e0, e1]
    have hshift : ∑ i : Fin n, |lf α β (V (i + s + 1)) - lf α β (V (i + s))| =
        ∑ i : Fin n, |lf α β (V (i + 1)) - lf α β (V i)| :=
      Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)
    rw [← hshift, ← hre, hsum]
    simp [w, W, rotSeq, Nat.mod_eq_of_lt hsl]

/-- **The L1 perimeter of a convex polygon** is twice the sum of the width and
height of its bounding box. -/
theorem l1_perimeter_eq {n : ℕ} [NeZero n] {V : Fin n → Point2D} (hn : 3 ≤ n)
    (hV : StrictlyConvexSeq V) :
    ∃ sx Mx sy My : Fin n, (∀ i, (V sx).x ≤ (V i).x ∧ (V i).x ≤ (V Mx).x) ∧
      (∀ i, (V sy).y ≤ (V i).y ∧ (V i).y ≤ (V My).y) ∧
      ∑ i, l1 (V (i + 1) - V i) = 2 * (((V Mx).x - (V sx).x) + ((V My).y - (V sy).y)) := by
  obtain ⟨sx, Mx, hx, hsx⟩ := sum_abs_lf_eq hn hV 1 0
  obtain ⟨sy, My, hy, hsy⟩ := sum_abs_lf_eq hn hV 0 1
  simp only [lf, one_mul, zero_mul, add_zero, zero_add] at hx hsx hy hsy
  refine ⟨sx, Mx, sy, My, hx, hy, ?_⟩
  simp only [l1, x_sub, y_sub, Finset.sum_add_distrib, hsx, hsy]
  ring

/-- A convex polygon in a `w × h` box has L1 perimeter at most `2 (w + h)`. -/
theorem l1_perimeter_le {n : ℕ} [NeZero n] {V : Fin n → Point2D} (hn : 3 ≤ n)
    (hV : StrictlyConvexSeq V) {x₀ y₀ w h : ℝ}
    (hbox : ∀ i, x₀ ≤ (V i).x ∧ (V i).x ≤ x₀ + w ∧ y₀ ≤ (V i).y ∧ (V i).y ≤ y₀ + h) :
    ∑ i, l1 (V (i + 1) - V i) ≤ 2 * (w + h) := by
  obtain ⟨sx, Mx, sy, My, -, -, heq⟩ := l1_perimeter_eq hn hV
  rw [heq]
  have := hbox sx; have := hbox Mx; have := hbox sy; have := hbox My
  linarith

/-- Points of a strictly convex polygon with `n ≥ 3` vertices are distinct. -/
theorem StrictlyConvexSeq.injective {n : ℕ} {V : Fin n → Point2D} (hn : 3 ≤ n)
    (hV : StrictlyConvexSeq V) : Function.Injective V := by
  intro i j hij
  by_contra hne
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := fun l _ => by
      by_cases hl : l = i
      · simp [hl]
      · simp [hcon l hl]
    have := Finset.card_le_card this
    simp at this
    have := Finset.card_le_two (a := i) (b := j)
    omega
  -- some ordering of `i, j, k` turns left, but two of its points coincide
  have hz : ∀ a b c : Fin n, a < b → b < c → 0 < orient (V a) (V b) (V c) := hV
  rcases lt_or_gt_of_ne hne with h | h
  · rcases lt_or_gt_of_ne hki with h2 | h2
    · have := hz k i j h2 h; simp [hij] at this
    · rcases lt_or_gt_of_ne hkj with h3 | h3
      · have := hz i k j h2 h3; simp [hij] at this
      · have := hz i j k h h3; simp [hij] at this
  · rcases lt_or_gt_of_ne hkj with h2 | h2
    · have := hz k j i h2 h; simp [hij] at this
    · rcases lt_or_gt_of_ne hki with h3 | h3
      · have := hz j k i h2 h3; simp [hij] at this
      · have := hz j i k h h3; simp [hij] at this

/-- A convex chain (`Extremal/Fan.lean`), read from its base point, is a
strictly convex polygon: local left turns plus the angular order give left
turns at every triple (`chain_convex`). -/
theorem ConvexChain.exists_seq {n : ℕ} (hn : 3 ≤ n) {x : Fin n → Point2D} (h : ConvexChain x) :
    ∃ σ : Fin n → Fin n, Function.Injective σ ∧ StrictlyConvexSeq (x ∘ σ) := by
  obtain ⟨i₀, q, -, hord, hloc⟩ := h
  let σ : Fin n → Fin n := fun k => if k.val = 0 then i₀ else q (k.val - 1)
  have hconv : StrictlyConvexSeq (x ∘ σ) := by
    intro i j k hij hjk
    have hj : j.val ≠ 0 := by have := Fin.lt_def.mp hij; omega
    have hk : k.val ≠ 0 := by have := Fin.lt_def.mp hij; have := Fin.lt_def.mp hjk; omega
    have hij' := Fin.lt_def.mp hij
    have hjk' := Fin.lt_def.mp hjk
    have hkn := k.isLt
    simp only [Function.comp, σ, hj, hk, ↓reduceIte]
    split_ifs with hi
    · exact hord _ _ (by omega) (by omega)
    · exact chain_convex (O := x i₀) (m := n - 1) (fun a => x (q a)) hord hloc _ _ _
        (by omega) (by omega) (by omega)
  exact ⟨σ, (hconv.injective hn).of_comp, hconv⟩

/-- In `Fin n` with `n ≥ 3`, three consecutive indices are distinct. -/
theorem fin_three_consecutive {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i ≠ i + 1 ∧ i + 1 ≠ i + 1 + 1 ∧ i ≠ i + 1 + 1 := by
  have h1 : ∀ j : Fin n, j ≠ j + 1 := by
    intro j h
    have := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)] at this
    rcases Nat.lt_or_ge (j.val + 1) n with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at this; omega
    · rw [show j.val + 1 = n by omega, Nat.mod_self] at this; omega
  refine ⟨h1 i, h1 (i + 1), fun h => ?_⟩
  have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)] at this
  have hi := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) n with hl | hl
  · rw [Nat.mod_eq_of_lt hl] at this
    rcases Nat.lt_or_ge (i.val + 1 + 1) n with hl' | hl'
    · rw [Nat.mod_eq_of_lt hl'] at this; omega
    · rw [show i.val + 1 + 1 = n by omega, Nat.mod_self] at this; omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show 1 < n by omega)]
      at this
    omega

/-- **A small ear of a convex polygon in a box.** `n ≥ 3` points forming a convex
chain inside a `w × h` box have three distinct ones spanning area at most
`2 (w + h)² / n²`. -/
theorem exists_small_triangle_of_convexChain {n : ℕ} (hn : 3 ≤ n) {x : Fin n → Point2D}
    (hc : ConvexChain x) {x₀ y₀ w h : ℝ}
    (hbox : ∀ i, x₀ ≤ (x i).x ∧ (x i).x ≤ x₀ + w ∧ y₀ ≤ (x i).y ∧ (x i).y ≤ y₀ + h) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |orient (x i) (x j) (x k)| / 2 ≤ (2 * (w + h)) ^ 2 / (2 * n ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨σ, hσ, hconv⟩ := hc.exists_seq hn
  obtain ⟨i, hi⟩ := exists_small_ear (x ∘ σ) (l1_perimeter_le hn hconv fun i => hbox (σ i))
  obtain ⟨d1, d2, d3⟩ := fin_three_consecutive hn i
  exact ⟨σ i, σ (i + 1), σ (i + 1 + 1), hσ.ne d1, hσ.ne d3, hσ.ne d2, hi⟩

end LeapsInBounds.Proofs.HeilbronnHull
end

-- From LeanComputationalGeometry/Clip.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull

open Set Point2D
section Real

variable {a b : Point2D}
/-- Orientation is affine along a segment, written with the two weights. -/
theorem orient_comb (a b u v : Point2D) {α β : ℝ} (h : α + β = 1) :
    orient a b (α • u + β • v) = α * orient a b u + β * orient a b v := by
  obtain rfl : α = 1 - β := by linarith
  exact orient_lineMap a b u v β

end Real

end LeapsInBounds.Proofs.HeilbronnHull

end

-- From LeanComputationalGeometry/Extremal/Triangulation.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull

open Set Point2D MeasureTheory

/-- A point of `LexAfter P` on the ray from `P` through another such point
inherits strict orientations: the non-strict half of `orient_trans`. -/
theorem orient_trans_nonstrict {P u v w : Point2D} (hu : LexAfter P u) (hv : LexAfter P v)
    (hw : LexAfter P w) (h₁ : 0 ≤ orient P u v) (h₂ : 0 < orient P v w) : 0 < orient P u w := by
  rcases h₁.lt_or_eq with h₁ | h₁
  · exact orient_trans hu hv hw h₁ h₂
  simp only [orient_def] at *
  rcases hv with hv | ⟨hv, hvy⟩
  · -- `v` strictly to the right: `vx · (u × w) = ux · (v × w) + wx · (u × v)`
    have id : (v.x - P.x) * ((u.x - P.x) * (w.y - P.y) - (u.y - P.y) * (w.x - P.x)) =
        (u.x - P.x) * ((v.x - P.x) * (w.y - P.y) - (v.y - P.y) * (w.x - P.x)) +
          (w.x - P.x) * ((u.x - P.x) * (v.y - P.y) - (u.y - P.y) * (v.x - P.x)) := by ring
    have hux : 0 < u.x - P.x := by
      rcases hu with hu | ⟨hu, huy⟩
      · linarith
      · exfalso
        have h0 : u.x - P.x = 0 := by linarith
        rw [h0] at h₁
        have : (u.y - P.y) * (v.x - P.x) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> linarith
    rw [← h₁, mul_zero, add_zero] at id
    have : 0 < (v.x - P.x) * ((u.x - P.x) * (w.y - P.y) - (u.y - P.y) * (w.x - P.x)) := by
      rw [id]; exact mul_pos hux h₂
    exact pos_of_mul_pos_right this (by linarith)
  · -- `v` straight above `P`: then `w` would be to the left
    exfalso
    have hwx : 0 ≤ w.x - P.x := by rcases hw with hw | hw <;> [linarith; linarith [hw.1]]
    have : v.x - P.x = 0 := by linarith
    rw [this] at h₂
    nlinarith

/-- The next position of `S` after `a` (or `a` itself if there is none). -/
noncomputable def nxt (S : Finset ℕ) (a : ℕ) : ℕ :=
  if h : (S.filter (a < ·)).Nonempty then (S.filter (a < ·)).min' h else a

/-- The previous position of `S` before `a` (or `a` itself if there is none). -/
noncomputable def prv (S : Finset ℕ) (a : ℕ) : ℕ :=
  if h : (S.filter (· < a)).Nonempty then (S.filter (· < a)).max' h else a

theorem nxt_spec {S : Finset ℕ} {a c : ℕ} (hc : c ∈ S) (hac : a < c) :
    nxt S a ∈ S ∧ a < nxt S a ∧ nxt S a ≤ c ∧ ∀ d ∈ S, a < d → nxt S a ≤ d := by
  have hne : (S.filter (a < ·)).Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, hac⟩⟩
  have hmem := Finset.min'_mem _ hne
  simp only [Finset.mem_filter] at hmem
  simp only [nxt, hne, ↓reduceDIte]
  exact ⟨hmem.1, hmem.2, Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hc, hac⟩),
    fun d hd had => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hd, had⟩)⟩

theorem prv_spec {S : Finset ℕ} {a c : ℕ} (hc : c ∈ S) (hca : c < a) :
    prv S a ∈ S ∧ prv S a < a ∧ c ≤ prv S a ∧ ∀ d ∈ S, d < a → d ≤ prv S a := by
  have hne : (S.filter (· < a)).Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, hca⟩⟩
  have hmem := Finset.max'_mem _ hne
  simp only [Finset.mem_filter] at hmem
  simp only [prv, hne, ↓reduceDIte]
  exact ⟨hmem.1, hmem.2, Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hc, hca⟩),
    fun d hd hda => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hd, hda⟩)⟩

/-- Removing `b` changes the successor only of its predecessor. -/
theorem nxt_erase {S : Finset ℕ} {a b : ℕ} (hc : ∃ c ∈ S.erase b, a < c) :
    nxt (S.erase b) a = if nxt S a = b then nxt S b else nxt S a := by
  obtain ⟨c, hcS, hac⟩ := hc
  have hcS' := Finset.mem_of_mem_erase hcS
  obtain ⟨n1, n2, n3, n4⟩ := nxt_spec hcS' hac
  obtain ⟨e1, e2, e3, e4⟩ := nxt_spec hcS hac
  split_ifs with hb
  · -- `b` was the successor: the new successor is `b`'s successor
    have hbc : b < c := lt_of_le_of_ne (hb ▸ n3) (fun h => (Finset.ne_of_mem_erase hcS) h.symm)
    obtain ⟨m1, m2, m3, m4⟩ := nxt_spec hcS' hbc
    apply le_antisymm
    · exact e4 _ (Finset.mem_erase.mpr ⟨fun h => by omega, m1⟩) (by omega)
    · apply m4 _ (Finset.mem_of_mem_erase e1)
      rcases lt_or_eq_of_le (hb ▸ n4 _ (Finset.mem_of_mem_erase e1) e2) with h | h
      · exact h
      · exact absurd h.symm (Finset.ne_of_mem_erase e1)
  · apply le_antisymm
    · exact e4 _ (Finset.mem_erase.mpr ⟨hb, n1⟩) n2
    · exact n4 _ (Finset.mem_of_mem_erase e1) e2

open Classical in
/-- The number of points not in the convex hull of the others: the vertices of
the convex hull. -/
noncomputable def hullCount {n : ℕ} (x : Fin n → Point2D) : ℕ :=
  (Finset.univ.filter fun i => x i ∉ convexHull ℝ (x '' {j | j ≠ i})).card

section Scan

variable {n : ℕ} (x : Fin n → Point2D) (i₀ : Fin n) (q : ℕ → Fin n)

/-- `p` is in the fan of the polygon `P, Q_{s₀}, Q_{s₁}, …` with positions `S`. -/
def FanCover (S : Finset ℕ) (p : Point2D) : Prop :=
  ∃ a ∈ S, (∃ c ∈ S, a < c) ∧ p ∈ convexHull ℝ {x i₀, x (q a), x (q (nxt S a))}

variable {x i₀ q}

/-- A closed triangle is described by its edge signs when it turns left. -/
theorem mem_tri_of_ccw {a b c p : Point2D} (h : 0 < orient a b c) :
    p ∈ convexHull ℝ {a, b, c} ↔ 0 ≤ orient a b p ∧ 0 ≤ orient b c p ∧ 0 ≤ orient c a p :=
  Triangle.mem_toSet_iff_containsTest (T := ⟨a, b, c⟩) h p

/-- The reflex vertex `Q_b` lies in the triangle `P Q_u Q_w` of its neighbours. -/
theorem reflex_mem {u b w : ℕ}
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    (hub : u < b) (hbw : b < w) (hw : w < n - 1)
    (hrefl : orient (x (q u)) (x (q b)) (x (q w)) < 0) :
    x (q b) ∈ convexHull ℝ {x i₀, x (q u), x (q w)} := by
  rw [mem_tri_of_ccw (hord u w (hub.trans hbw) hw)]
  refine ⟨(hord u b hub (by omega)).le, ?_, ?_⟩
  · rw [orient_swap₂₃] at hrefl; linarith
  · have := hord b w hbw hw
    have e : orient (x (q w)) (x i₀) (x (q b)) = orient (x i₀) (x (q b)) (x (q w)) := by
      simp only [orient_def]; ring
    rw [e]; exact this.le

/-- **The pocket misses the fan.** The interior of the pocket triangle at a
reflex vertex `b` of `S` (neighbours `u = prv S b`, `w = nxt S b`) does not
meet the closed fan of `S`. -/
theorem pocket_disjoint {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1)
    (hlex : ∀ a, a < n - 1 → LexAfter (x i₀) (x (q a)))
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {b : ℕ} (hb : b ∈ S) (hu : ∃ c ∈ S, c < b) (hw : ∃ c ∈ S, b < c)
    (hrefl : orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b))) < 0)
    {p : Point2D}
    (hp : p ∈ interior (convexHull ℝ {x (q (prv S b)), x (q (nxt S b)), x (q b)})) :
    ¬ FanCover x i₀ q S p := by
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨cw, hcw, hbcw⟩ := hw
  obtain ⟨u1, u2, -, u4⟩ := prv_spec hcu hcub
  obtain ⟨w1, w2, -, w4⟩ := nxt_spec hcw hbcw
  set u := prv S b
  set w := nxt S b
  set P := x i₀
  set A := x (q u); set B := x (q b); set C := x (q w)
  have hwn := hS w w1
  have hD : 0 < orient A C B := by rw [orient_swap₂₃]; linarith
  obtain ⟨k1, k2, k3⟩ := (Triangle.mem_interior_toSet_iff (T := ⟨A, C, B⟩) hD p).mp hp
  have hPAB := hord u b u2 (by omega)
  have hPAC := hord u w (by omega) hwn
  have hPBC := hord b w w2 hwn
  have i1 : orient A C B * orient P A p =
      orient A C p * orient P A B + orient B A p * orient P A C := by simp only [orient_def]; ring
  have i2 : orient A C B * orient P p C =
      orient C B p * orient P A C + orient A C p * orient P B C := by simp only [orient_def]; ring
  have hA : 0 < orient P A p := pos_of_mul_pos_right (by rw [i1]; positivity) hD.le
  have hC : 0 < orient P p C := pos_of_mul_pos_right (by rw [i2]; positivity) hD.le
  have hpH : LexAfter P p := lexAfter_of_between (hlex u (by omega)) (hlex w hwn) hPAC hA hC
  rintro ⟨a, ha, ⟨c, hc, hac⟩, hpa⟩
  obtain ⟨n1, n2, n3, n4⟩ := nxt_spec hc hac
  have han := hS a ha
  have hnn := hS _ n1
  obtain ⟨f1, f2, f3⟩ := (mem_tri_of_ccw (hord a _ n2 hnn)).mp hpa
  have f3' : 0 ≤ orient P p (x (q (nxt S a))) := by rw [orient_rotate]; exact f3
  rcases lt_trichotomy a u with hau | rfl | hau
  · -- before the pocket: the fan triangle ends at or before `u`
    have hle : nxt S a ≤ u := n4 u u1 hau
    rcases hle.lt_or_eq with hlt | heq
    · have := orient_trans_nonstrict hpH (hlex _ hnn) (hlex u (by omega)) f3' (hord _ u hlt (by omega))
      rw [orient_swap₂₃] at this; linarith
    · rw [heq] at f3'; rw [orient_swap₂₃] at f3'; linarith
  · -- the fan triangle at `u` ends at `b`, across the edge `u b`
    have : nxt S u = b := le_antisymm (n4 b hb u2) (by
      by_contra hlt; push Not at hlt
      have := u4 _ n1 hlt; omega)
    rw [this] at f2
    rw [orient_swap₁₂] at k3; linarith
  · rcases lt_trichotomy a b with hab | rfl | hab
    · have := u4 a ha hab; omega
    · -- the fan triangle at `b` ends at `w`, across the edge `b w`
      rw [orient_swap₁₂] at k2; linarith
    · have hwa : w ≤ a := w4 a ha hab
      rcases hwa.lt_or_eq with hlt | heq
      · have := orient_trans hpH (hlex w hwn) (hlex a han) hC (hord w a hlt han)
        rw [orient_swap₂₃] at this; linarith
      · rw [← heq] at f1; rw [orient_swap₂₃] at hC; linarith

/-- The successor of `prv S b` is `b`. -/
theorem nxt_prv {S : Finset ℕ} {b : ℕ} (hb : b ∈ S) (hu : ∃ c ∈ S, c < b) : nxt S (prv S b) = b := by
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨u1, u2, -, u4⟩ := prv_spec hcu hcub
  obtain ⟨n1, n2, n3, n4⟩ := nxt_spec hb u2
  refine le_antisymm n3 ?_
  by_contra hlt; push Not at hlt
  have := u4 _ n1 hlt; omega

/-- If the successor of `a` is `b`, then `a` is the predecessor of `b`. -/
theorem prv_of_nxt {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hab : a < b) (hn : nxt S a = b) :
    prv S b = a := by
  obtain ⟨u1, -, u3, -⟩ := prv_spec ha hab
  refine le_antisymm ?_ u3
  by_contra hlt; push Not at hlt
  have := (nxt_spec u1 hlt).2.2.1
  have := (prv_spec ha hab).2.1
  omega

/-- **The fan region does not shrink.** Removing a reflex vertex `b`, every
point of the old fan is in the new one. -/
theorem cover_erase {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1)
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {b : ℕ} (hb : b ∈ S) (hu : ∃ c ∈ S, c < b) (hw : ∃ c ∈ S, b < c)
    (hrefl : orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b))) < 0) {p : Point2D}
    (hp : FanCover x i₀ q S p) : FanCover x i₀ q (S.erase b) p := by
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨cw, hcw, hbcw⟩ := hw
  obtain ⟨u1, u2, -, -⟩ := prv_spec hcu hcub
  obtain ⟨w1, w2, -, -⟩ := nxt_spec hcw hbcw
  have hwn := hS _ w1
  have hQb := reflex_mem hord u2 w2 hwn hrefl
  have hu' : prv S b ∈ S.erase b := Finset.mem_erase.mpr ⟨u2.ne, u1⟩
  have hw' : nxt S b ∈ S.erase b := Finset.mem_erase.mpr ⟨w2.ne', w1⟩
  have hnu : nxt (S.erase b) (prv S b) = nxt S b := by
    rw [nxt_erase ⟨_, hw', u2.trans w2⟩]
    simp only [nxt_prv hb ⟨cu, hcu, hcub⟩, ↓reduceIte]
  have big : convexHull ℝ {x i₀, x (q (prv S b)), x (q (nxt S (prv S b)))} ⊆
        convexHull ℝ {x i₀, x (q (prv S b)), x (q (nxt S b))} ∧
      convexHull ℝ {x i₀, x (q b), x (q (nxt S b))} ⊆
        convexHull ℝ {x i₀, x (q (prv S b)), x (q (nxt S b))} := by
    rw [nxt_prv hb ⟨cu, hcu, hcub⟩]
    constructor <;> refine convexHull_min ?_ (convex_convexHull ℝ _) <;> intro y hy <;>
      simp only [mem_insert_iff, mem_singleton_iff] at hy <;>
      rcases hy with rfl | rfl | rfl <;>
      first | exact hQb | exact subset_convexHull ℝ _ (by simp)
  obtain ⟨a, ha, ⟨c, hc, hac⟩, hpa⟩ := hp
  by_cases hab : a = b
  · subst hab
    exact ⟨prv S a, hu', ⟨_, hw', u2.trans w2⟩, by rw [hnu]; exact big.2 hpa⟩
  by_cases hau : a = prv S b
  · subst hau
    exact ⟨prv S b, hu', ⟨_, hw', u2.trans w2⟩, by rw [hnu]; exact big.1 hpa⟩
  -- elsewhere the triangle is unchanged
  have hn1 := nxt_spec hc hac
  have hnb : nxt S a ≠ b := fun h => hau (prv_of_nxt ha (h ▸ hn1.2.1) h).symm
  refine ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, ⟨nxt S a, Finset.mem_erase.mpr ⟨hnb, hn1.1⟩, hn1.2.1⟩, ?_⟩
  rw [nxt_erase ⟨nxt S a, Finset.mem_erase.mpr ⟨hnb, hn1.1⟩, hn1.2.1⟩]
  simp only [hnb, ↓reduceIte]
  exact hpa

/-- The pocket lies in the new fan (the triangle at `u`, now ending at `w`). -/
theorem pocket_cover {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1)
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {b : ℕ} (hb : b ∈ S) (hu : ∃ c ∈ S, c < b) (hw : ∃ c ∈ S, b < c)
    (hrefl : orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b))) < 0) {p : Point2D}
    (hp : p ∈ convexHull ℝ {x (q (prv S b)), x (q (nxt S b)), x (q b)}) :
    FanCover x i₀ q (S.erase b) p := by
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨cw, hcw, hbcw⟩ := hw
  obtain ⟨u1, u2, -, -⟩ := prv_spec hcu hcub
  obtain ⟨w1, w2, -, -⟩ := nxt_spec hcw hbcw
  have hQb := reflex_mem hord u2 w2 (hS _ w1) hrefl
  have hw' : nxt S b ∈ S.erase b := Finset.mem_erase.mpr ⟨w2.ne', w1⟩
  refine ⟨prv S b, Finset.mem_erase.mpr ⟨u2.ne, u1⟩, ⟨_, hw', u2.trans w2⟩, ?_⟩
  rw [nxt_erase ⟨_, hw', u2.trans w2⟩]
  simp only [nxt_prv hb ⟨cu, hcu, hcub⟩, ↓reduceIte]
  refine convexHull_min ?_ (convex_convexHull ℝ _) hp
  intro y hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact hQb

/-- **Splitting a triangle at an inner point.** If `B` is strictly inside the
counterclockwise triangle `P A C`, the triangle is the union of `P A B`,
`P B C` and `A C B`. -/
theorem tri_split {P A B C p : Point2D} (hPAB : 0 < orient P A B) (hPBC : 0 < orient P B C)
    (hACB : 0 < orient A C B) (hPAC : 0 < orient P A C) (hp : p ∈ convexHull ℝ {P, A, C}) :
    p ∈ convexHull ℝ {P, A, B} ∨ p ∈ convexHull ℝ {P, B, C} ∨ p ∈ convexHull ℝ {A, C, B} := by
  obtain ⟨h1, h2, h3⟩ := (mem_tri_of_ccw hPAC).mp hp
  rw [mem_tri_of_ccw hPAB, mem_tri_of_ccw hPBC, mem_tri_of_ccw hACB]
  -- the three orientations at `B` are tied by positive weights
  have id : orient A C B * orient B P p + orient P B C * orient B A p +
      orient P A B * orient B C p = 0 := by simp only [orient_def]; ring
  have e1 : orient A B p = -orient B A p := by simp only [orient_def]; ring
  have e2 : orient P B p = -orient B P p := by simp only [orient_def]; ring
  have e3 : orient C B p = -orient B C p := by simp only [orient_def]; ring
  rw [e1, e2, e3]
  by_cases c1 : 0 ≤ orient B P p ∧ orient B A p ≤ 0
  · exact Or.inl ⟨h1, by linarith [c1.2], c1.1⟩
  by_cases c2 : orient B P p ≤ 0 ∧ 0 ≤ orient B C p
  · exact Or.inr (Or.inl ⟨by linarith [c2.1], c2.2, h3⟩)
  by_cases c3 : 0 ≤ orient B A p ∧ orient B C p ≤ 0
  · exact Or.inr (Or.inr ⟨h2, by linarith [c3.2], c3.1⟩)
  exfalso
  simp only [not_and, not_le] at c1 c2 c3
  rcases lt_trichotomy (orient B P p) 0 with hu | hu | hu
  · have hw := c2 hu.le
    have hv : orient B A p < 0 := by
      by_contra h; push Not at h; linarith [c3 h]
    nlinarith [mul_pos hACB (neg_pos.mpr hu), mul_pos hPBC (neg_pos.mpr hv),
      mul_pos hPAB (neg_pos.mpr hw)]
  · have hv := c1 hu.ge
    have hw := c2 hu.le
    linarith [c3 hv.le]
  · have hv := c1 hu.le
    have hw : 0 < orient B C p := by
      by_contra h; push Not at h; linarith [c3 hv.le, h]
    nlinarith [mul_pos hACB hu, mul_pos hPBC hv, mul_pos hPAB hw]

/-- **The fan is exactly covered.** If the triangles `G` cover the fan of `S`,
then after removing the reflex vertex `b` the triangles `G` and the pocket
cover the new fan: the new triangle at `prv S b` splits at `Q_b` into the two
old fan triangles and the pocket. -/
theorem cover_step {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1)
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {b : ℕ} (hb : b ∈ S) (hu : ∃ c ∈ S, c < b) (hw : ∃ c ∈ S, b < c)
    (hrefl : orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b))) < 0)
    {G : Finset (Fin n × Fin n × Fin n)}
    (hcov : ∀ p, FanCover x i₀ q S p → ∃ t ∈ G, p ∈ (triOf x t).toSet) :
    ∀ p, FanCover x i₀ q (S.erase b) p →
      ∃ t ∈ insert (q (prv S b), q (nxt S b), q b) G, p ∈ (triOf x t).toSet := by
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨cw, hcw, hbcw⟩ := hw
  obtain ⟨u1, u2, -, -⟩ := prv_spec hcu hcub
  obtain ⟨w1, w2, -, -⟩ := nxt_spec hcw hbcw
  have hwn := hS _ w1
  have hbn := hS _ hb
  have hw' : nxt S b ∈ S.erase b := Finset.mem_erase.mpr ⟨w2.ne', w1⟩
  have hnub : nxt S (prv S b) = b := nxt_prv hb ⟨cu, hcu, hcub⟩
  have hnu : nxt (S.erase b) (prv S b) = nxt S b := by
    rw [nxt_erase ⟨_, hw', u2.trans w2⟩]
    simp only [hnub, ↓reduceIte]
  have hACB : 0 < orient (x (q (prv S b))) (x (q (nxt S b))) (x (q b)) := by
    rw [orient_swap₂₃]; linarith
  rintro p ⟨a, ha, ⟨c, hc, hac⟩, hpa⟩
  have haS := Finset.mem_of_mem_erase ha
  by_cases hau : a = prv S b
  · rw [hau, hnu] at hpa
    rcases tri_split (hord _ _ u2 hbn) (hord _ _ w2 hwn) hACB (hord _ _ (u2.trans w2) hwn) hpa
      with h | h | h
    · obtain ⟨t, ht, hpt⟩ := hcov p ⟨prv S b, u1, ⟨b, hb, u2⟩, by rw [hnub]; exact h⟩
      exact ⟨t, Finset.mem_insert_of_mem ht, hpt⟩
    · obtain ⟨t, ht, hpt⟩ := hcov p ⟨b, hb, ⟨_, w1, w2⟩, h⟩
      exact ⟨t, Finset.mem_insert_of_mem ht, hpt⟩
    · exact ⟨_, Finset.mem_insert_self _ _, h⟩
  · have hcS : c ∈ S := Finset.mem_of_mem_erase hc
    have hn1 := nxt_spec hcS hac
    have hnb : nxt S a ≠ b := fun h => hau (prv_of_nxt haS (h ▸ hn1.2.1) h).symm
    rw [nxt_erase ⟨c, hc, hac⟩] at hpa
    simp only [hnb, ↓reduceIte] at hpa
    obtain ⟨t, ht, hpt⟩ := hcov p ⟨a, haS, ⟨c, hcS, hac⟩, hpa⟩
    exact ⟨t, Finset.mem_insert_of_mem ht, hpt⟩

end Scan

/-- A counterclockwise triangle has an interior point (its centroid). -/
theorem exists_mem_interior_of_ccw {a b c : Point2D} (h : 0 < orient a b c) :
    ∃ p, p ∈ interior (convexHull ℝ {a, b, c}) := by
  refine ⟨(1 / 3 : ℝ) • (a + b + c), (Triangle.mem_interior_toSet_iff (T := ⟨a, b, c⟩) h _).mpr ?_⟩
  have e1 : orient a b ((1 / 3 : ℝ) • (a + b + c)) = orient a b c / 3 := by
    simp only [orient_def, x_smul, y_smul, x_add, y_add]; ring
  have e2 : orient b c ((1 / 3 : ℝ) • (a + b + c)) = orient a b c / 3 := by
    simp only [orient_def, x_smul, y_smul, x_add, y_add]; ring
  have e3 : orient c a ((1 / 3 : ℝ) • (a + b + c)) = orient a b c / 3 := by
    simp only [orient_def, x_smul, y_smul, x_add, y_add]; ring
  exact ⟨by rw [e1]; positivity, by rw [e2]; positivity, by rw [e3]; positivity⟩

section Scan

variable {n : ℕ} {x : Fin n → Point2D} {i₀ : Fin n} {q : ℕ → Fin n}

variable (x i₀ q) in
/-- The invariant of the scan: counterclockwise triangles, pairwise
interior-disjoint, inside the fan of the current polygon `S`, and all points
in the hull of `P` and the polygon's vertices. -/
def ScanInv (S : Finset ℕ) (G : Finset (Fin n × Fin n × Fin n)) : Prop :=
  (∀ t ∈ G, 0 < orient (x t.1) (x t.2.1) (x t.2.2)) ∧
    (G : Set (Fin n × Fin n × Fin n)).PairwiseDisjoint (fun t => interior (triOf x t).toSet) ∧
    (∀ t ∈ G, ∀ p ∈ (triOf x t).toSet, FanCover x i₀ q S p) ∧
    (∀ i, x i ∈ convexHull ℝ (insert (x i₀) ((fun a => x (q a)) '' (S : Set ℕ))))

variable (x i₀ q) in
/-- `Q_b` lies in a triangle of `P` and two other points. -/
def NonVertexAt (b : ℕ) : Prop :=
  ∃ u w, u ≠ b ∧ w ≠ b ∧ u < n - 1 ∧ w < n - 1 ∧ x (q b) ∈ convexHull ℝ {x i₀, x (q u), x (q w)}

variable (x q) in
/-- The polygon `S` turns left at every vertex with two neighbours. -/
def NoReflex (S : Finset ℕ) : Prop :=
  ∀ b ∈ S, (∃ c ∈ S, c < b) → (∃ c ∈ S, b < c) → 0 < orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b)))

theorem q_ne (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {a c : ℕ} (hac : a ≠ c) (ha : a < n - 1) (hc : c < n - 1) : q a ≠ q c := by
  intro h
  rcases lt_or_gt_of_ne hac with h1 | h1
  · have := hord a c h1 hc; rw [h] at this; simp at this
  · have := hord c a h1 ha; rw [h] at this; simp at this

/-- **The scan.** From any state satisfying the invariant, removing reflex
vertices one at a time (adding their pockets) reaches a polygon with no reflex
vertex; each removal adds one triangle, and every removed point lies in a
triangle of `P` and two other points. -/
theorem scan (hx : NoThreeCollinear x)
    (hlex : ∀ a, a < n - 1 → LexAfter (x i₀) (x (q a)))
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b))) :
    ∀ k (S : Finset ℕ) (G : Finset (Fin n × Fin n × Fin n)), S.card = k →
      (∀ a ∈ S, a < n - 1) → ScanInv x i₀ q S G →
      (∀ p, FanCover x i₀ q S p → ∃ t ∈ G, p ∈ (triOf x t).toSet) →
      ∃ S' G', S' ⊆ S ∧ G ⊆ G' ∧ ScanInv x i₀ q S' G' ∧ G'.card + S'.card = G.card + S.card ∧
        (∀ b ∈ S, b ∉ S' → NonVertexAt x i₀ q b ∧ (∃ c ∈ S, c < b) ∧ ∃ c ∈ S, b < c) ∧
        NoReflex x q S' ∧ (∀ p, FanCover x i₀ q S' p → ∃ t ∈ G', p ∈ (triOf x t).toSet) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S G hk hS hinv hcovG
  by_cases hr : NoReflex x q S
  · exact ⟨S, G, subset_rfl, subset_rfl, hinv, rfl, fun b hb hb' => absurd hb hb', hr, hcovG⟩
  simp only [NoReflex, not_forall, not_lt] at hr
  obtain ⟨b, hb, hu, hw, hle⟩ := hr
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨cw, hcw, hbcw⟩ := hw
  obtain ⟨u1, u2, -, -⟩ := prv_spec hcu hcub
  obtain ⟨w1, w2, -, -⟩ := nxt_spec hcw hbcw
  have hbn := hS b hb
  have hwn := hS _ w1
  have hun := hS _ u1
  have hrefl : orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b))) < 0 :=
    lt_of_le_of_ne hle (hx _ _ _ (q_ne hord u2.ne hun hbn) (q_ne hord (u2.trans w2).ne hun hwn)
      (q_ne hord w2.ne hbn hwn))
  set t : Fin n × Fin n × Fin n := (q (prv S b), q (nxt S b), q b)
  have hccw : 0 < orient (x t.1) (x t.2.1) (x t.2.2) := by
    show 0 < orient (x (q (prv S b))) (x (q (nxt S b))) (x (q b))
    rw [orient_swap₂₃]; linarith
  obtain ⟨hdist, hdisj, hcov, hhull⟩ := hinv
  have hmiss : ∀ p ∈ interior (triOf x t).toSet, ¬ FanCover x i₀ q S p := fun p hp =>
    pocket_disjoint hS hlex hord hb ⟨cu, hcu, hcub⟩ ⟨cw, hcw, hbcw⟩ hrefl hp
  have htG : t ∉ G := by
    intro htG
    obtain ⟨p, hp⟩ := exists_mem_interior_of_ccw hccw
    exact hmiss p hp (hcov t htG p (interior_subset hp))
  have hinv' : ScanInv x i₀ q (S.erase b) (insert t G) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t' ht'
      rcases Finset.mem_insert.mp ht' with rfl | ht'
      · exact hccw
      · exact hdist t' ht'
    · rw [Finset.coe_insert]
      refine hdisj.insert fun t' ht' _ => ?_
      rw [Set.disjoint_left]
      intro p hp hp'
      exact hmiss p hp (hcov t' ht' p (interior_subset hp'))
    · intro t' ht' p hp
      rcases Finset.mem_insert.mp ht' with rfl | ht'
      · exact pocket_cover hS hord hb ⟨cu, hcu, hcub⟩ ⟨cw, hcw, hbcw⟩ hrefl hp
      · exact cover_erase hS hord hb ⟨cu, hcu, hcub⟩ ⟨cw, hcw, hbcw⟩ hrefl (hcov t' ht' p hp)
    · intro i
      refine convexHull_min ?_ (convex_convexHull ℝ _) (hhull i)
      intro y hy
      rcases (Set.mem_insert_iff.mp hy) with rfl | ⟨a, ha, rfl⟩
      · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      by_cases hab : a = b
      · subst hab
        refine convexHull_mono ?_ (reflex_mem hord u2 w2 hwn hrefl)
        intro z hz
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨prv S a, by simp [u2.ne, u1], rfl⟩
        · exact Set.mem_insert_of_mem _ ⟨nxt S a, by simp [w2.ne', w1], rfl⟩
      · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨a, by simp [hab, ha], rfl⟩)
  have hcard : (S.erase b).card < k := by
    have := Finset.card_pos.mpr ⟨b, hb⟩
    rw [Finset.card_erase_of_mem hb, ← hk]; omega
  obtain ⟨S', G', hsub, hGG, hinv'', hc, hnv, hnr, hcov'⟩ := ih _ hcard (S.erase b) (insert t G) rfl
    (fun a ha => hS a (Finset.mem_of_mem_erase ha)) hinv'
    (cover_step hS hord hb ⟨cu, hcu, hcub⟩ ⟨cw, hcw, hbcw⟩ hrefl hcovG)
  refine ⟨S', G', hsub.trans (Finset.erase_subset _ _),
    (Finset.subset_insert _ _).trans hGG, hinv'', ?_, ?_, hnr, hcov'⟩
  · rw [hc, Finset.card_insert_of_notMem htG, Finset.card_erase_of_mem hb]
    have := Finset.card_pos.mpr ⟨b, hb⟩
    omega
  · intro b' hb' hb''
    by_cases hbb : b' = b
    · subst hbb
      exact ⟨⟨prv S b', nxt S b', u2.ne, w2.ne', hun, hwn, reflex_mem hord u2 w2 hwn hrefl⟩,
        ⟨cu, hcu, hcub⟩, ⟨cw, hcw, hbcw⟩⟩
    · obtain ⟨h1, ⟨c1, hc1, hc1'⟩, ⟨c2, hc2, hc2'⟩⟩ := hnv b' (Finset.mem_erase.mpr ⟨hbb, hb'⟩) hb''
      exact ⟨h1, ⟨c1, Finset.mem_of_mem_erase hc1, hc1'⟩, ⟨c2, Finset.mem_of_mem_erase hc2, hc2'⟩⟩

theorem nxt_range {m a : ℕ} (ha : a + 1 < m) : nxt (Finset.range m) a = a + 1 := by
  obtain ⟨-, h2, h3, -⟩ := nxt_spec (Finset.mem_range.mpr ha) (Nat.lt_succ_self a)
  omega

/-- **The fan satisfies the invariant.** -/
theorem scanInv_fan (hlex : ∀ a, a < n - 1 → LexAfter (x i₀) (x (q a)))
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    (hq0 : ∀ a, a < n - 1 → q a ≠ i₀) (hsurj : ∀ i, i ≠ i₀ → ∃ a, a < n - 1 ∧ q a = i) :
    ScanInv x i₀ q (Finset.range (n - 1))
      ((Finset.range (n - 2)).image fun a => (i₀, q a, q (a + 1))) := by
  have mem : ∀ a, a + 1 < n - 1 → ∀ {p}, p ∈ interior (triOf x (i₀, q a, q (a + 1))).toSet →
      0 < orient (x i₀) (x (q a)) p ∧ 0 < orient (x i₀) p (x (q (a + 1))) := by
    intro a ha p hp
    obtain ⟨h1, -, h3⟩ := (Triangle.mem_interior_toSet_iff
      (show (triOf x (i₀, q a, q (a + 1))).IsCCW from hord a (a + 1) (by omega) ha) p).mp hp
    have h3' : 0 < orient (x (q (a + 1))) (x i₀) p := h3
    exact ⟨h1, by rw [orient_rotate]; exact h3'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range] at ha
    exact hord a (a + 1) (by omega) (by omega)
  · intro t ht t' ht' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ht'
    rw [Finset.mem_range] at ha ha'
    have haa : a ≠ a' := fun h => hne (by rw [h])
    rw [Function.onFun, Set.disjoint_left]
    have key : ∀ a a', a < a' → a' < n - 2 → ∀ p,
        p ∈ interior (triOf x (i₀, q a, q (a + 1))).toSet →
        p ∉ interior (triOf x (i₀, q a', q (a' + 1))).toSet := by
      intro a a' hlt ha' p hp hp'
      obtain ⟨-, k2⟩ := mem a (by omega) hp
      obtain ⟨m1, m2⟩ := mem a' (by omega) hp'
      have hpH := lexAfter_of_between (hlex a' (by omega)) (hlex (a' + 1) (by omega))
        (hord a' (a' + 1) (by omega) (by omega)) m1 m2
      rcases Nat.lt_or_ge (a + 1) a' with h | h
      · have := orient_trans hpH (hlex (a + 1) (by omega)) (hlex a' (by omega)) k2
          (hord (a + 1) a' h (by omega))
        rw [orient_swap₂₃] at this; linarith
      · have : a' = a + 1 := by omega
        rw [this] at m1; rw [orient_swap₂₃] at k2; linarith
    intro p hp hp'
    rcases lt_or_gt_of_ne haa with h | h
    · exact key a a' h ha' p hp hp'
    · exact key a' a h ha p hp' hp
  · intro t ht p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range] at ha
    refine ⟨a, Finset.mem_range.mpr (by omega), ⟨a + 1, Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
    rw [nxt_range (by omega)]
    exact hp
  · intro i
    by_cases hi : i = i₀
    · subst hi; exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    · obtain ⟨a, ha, rfl⟩ := hsurj i hi
      exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨a, by simp [ha], rfl⟩)

/-- **A vertex of a strictly convex polygon is a vertex of the hull.** If `B` is
inside the polygon's convex hull and does not contain the vertex `V j`, then
`V j` is not in the convex hull of `B`. (The line through the two neighbours of
`V j` has `V j` strictly on one side and every other vertex on the other side
or on it; the half-plane beyond, with `V j` added, is convex.) -/
theorem StrictlyConvexSeq.not_mem_convexHull {k : ℕ} {V : Fin k → Point2D} (hk : 3 ≤ k)
    (hV : StrictlyConvexSeq V) (j : Fin k) {B : Set Point2D}
    (hB : B ⊆ convexHull ℝ (Set.range V)) (hvB : V j ∉ B) : V j ∉ convexHull ℝ B := by
  set W := rotSeq V j
  have hpos : 0 < k := by omega
  have hjl := j.isLt
  have hW0 : W 0 = V j := by simp [W, rotSeq, Nat.mod_eq_of_lt hjl]
  set f : Point2D → ℝ := fun p => orient (W (k - 1)) (W 1) p
  have hf0 : f (W 0) < 0 := by
    have := rotSeq_convex hV j (show 0 < 1 by omega) (show 1 < k - 1 by omega) (by omega)
    have e : f (W 0) = -orient (W 0) (W 1) (W (k - 1)) := by
      simp only [f, orient_def]; ring
    rw [e]; linarith
  have hfm : ∀ m, 0 < m → m < k → 0 ≤ f (W m) := by
    intro m hm hmk
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · rcases Nat.lt_or_ge m (k - 1) with h2 | h2
      · have := rotSeq_convex hV j h1 h2 (by omega)
        have e : f (W m) = orient (W 1) (W m) (W (k - 1)) := by simp only [f, orient_def]; ring
        rw [e]; exact this.le
      · have : m = k - 1 := by omega
        subst this; simp [f, orient_def]
    · have : m = 1 := by omega
      subst this; simp only [f, orient_def]; nlinarith
  -- every vertex is some `W m`
  have hsurj : ∀ i : Fin k, ∃ m, m < k ∧ W m = V i := by
    intro i
    refine ⟨(i + k - j) % k, Nat.mod_lt _ hpos, ?_⟩
    simp only [W, rotSeq]; congr 1; ext
    simp only
    rw [Nat.mod_add_mod, show i + k - j + j = i + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  set C : Set Point2D := {p | f (W 0) < f p} ∪ {W 0}
  have hC : Convex ℝ C := by
    intro p hp p' hp' a b ha hb hab
    have hcomb : f (a • p + b • p') = a * f p + b * f p' := orient_comb _ _ p p' hab
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · left; show f (W 0) < f (a • p + b • p'); rw [hcomb]
      simp only [Set.mem_ofPred_eq] at hp hp'
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hp ha']
      · subst ha'; simp at hab; subst hab; simpa using hp'
    · rw [Set.mem_singleton_iff] at hp'; subst hp'
      rcases hb.lt_or_eq with hb' | hb'
      · rcases ha.lt_or_eq with ha' | ha'
        · left; show f (W 0) < f (a • p + b • W 0); rw [hcomb]
          simp only [Set.mem_ofPred_eq] at hp
          nlinarith [mul_lt_mul_of_pos_left hp ha']
        · right; subst ha'; simp at hab; subst hab; simp
      · left; subst hb'; simp at hab; subst hab; simpa using hp
    · rw [Set.mem_singleton_iff] at hp; subst hp
      rcases ha.lt_or_eq with ha' | ha'
      · rcases hb.lt_or_eq with hb' | hb'
        · left; show f (W 0) < f (a • W 0 + b • p'); rw [hcomb]
          simp only [Set.mem_ofPred_eq] at hp'
          nlinarith [mul_lt_mul_of_pos_left hp' hb']
        · right; subst hb'; simp at hab; subst hab; simp
      · left; subst ha'; simp at hab; subst hab; simpa using hp'
    · rw [Set.mem_singleton_iff] at hp hp'; subst hp hp'
      right; rw [Set.mem_singleton_iff, ← add_smul, hab, one_smul]
  have hrange : Set.range V ⊆ C := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm, hWm⟩ := hsurj i
    rw [← hWm]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact Or.inr rfl
    · exact Or.inl (lt_of_lt_of_le hf0 (hfm m hm0 hm))
  have hBC : B ⊆ {p | f (W 0) < f p} := by
    intro p hp
    rcases convexHull_min hrange hC (hB hp) with h | h
    · exact h
    · exact absurd (hW0 ▸ (Set.mem_singleton_iff.mp h) ▸ hp) hvB
  have hhalf : Convex ℝ {p | f (W 0) < f p} := by
    intro p hp p' hp' a b ha hb hab
    show f (W 0) < f (a • p + b • p')
    rw [show f (a • p + b • p') = a * f p + b * f p' from orient_comb _ _ p p' hab]
    simp only [Set.mem_ofPred_eq] at hp hp'
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_lt_mul_of_pos_left hp ha']
    · subst ha'; simp at hab; subst hab; simpa using hp'
  intro hv
  have := convexHull_min hBC hhalf hv
  rw [← hW0] at this
  have h' : f (W 0) < f (W 0) := this
  exact lt_irrefl _ h'

/-- Consecutive elements of a finite set of positions, in increasing order, are
successor and predecessor of each other. -/
theorem nxt_orderEmb {S : Finset ℕ} {c : ℕ} (h : S.card = c) {t : ℕ} (ht : t + 1 < c) :
    nxt S (S.orderEmbOfFin h ⟨t, by omega⟩) = S.orderEmbOfFin h ⟨t + 1, ht⟩ := by
  set e := S.orderEmbOfFin h
  have hlt : e ⟨t, by omega⟩ < e ⟨t + 1, ht⟩ := e.strictMono (by simp [Fin.lt_def])
  obtain ⟨n1, n2, n3, n4⟩ := nxt_spec (S.orderEmbOfFin_mem h ⟨t + 1, ht⟩) hlt
  refine le_antisymm n3 ?_
  have hmem : nxt S (e ⟨t, by omega⟩) ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact n1
  obtain ⟨r, hr⟩ := hmem
  rw [← hr] at n2 ⊢
  have : t < r.val := by
    by_contra hcon; push Not at hcon
    have := e.monotone (show r ≤ ⟨t, by omega⟩ from Fin.le_def.mpr hcon)
    omega
  exact e.monotone (Fin.le_def.mpr (by simp; omega))

/-- **The final polygon.** A polygon with no reflex vertex, read from `P`, is
strictly convex, and its vertices together with `P` are exactly the hull
vertices, given that every point is in its hull and every other position was
removed as a non-vertex. -/
theorem hullCount_eq (hn : 3 ≤ n) (hx : NoThreeCollinear x)
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    (hq0 : ∀ a, a < n - 1 → q a ≠ i₀) (hsurj : ∀ i, i ≠ i₀ → ∃ a, a < n - 1 ∧ q a = i)
    {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1) (h2 : 2 ≤ S.card) (hnr : NoReflex x q S)
    (hhull : ∀ i, x i ∈ convexHull ℝ (insert (x i₀) ((fun a => x (q a)) '' (S : Set ℕ))))
    (hrem : ∀ b, b < n - 1 → b ∉ S → NonVertexAt x i₀ q b) :
    hullCount x = S.card + 1 := by
  classical
  set c := S.card
  set e := S.orderEmbOfFin rfl
  have he : ∀ t : Fin c, e t ∈ S := fun t => S.orderEmbOfFin_mem rfl t
  -- the closed polygon `P, Q_{e 0}, …, Q_{e (c-1)}`
  let eN : ℕ → ℕ := fun t => if h : t < c then e ⟨t, h⟩ else 0
  let V : Fin (c + 1) → Point2D := fun j => if j.val = 0 then x i₀ else x (q (eN (j.val - 1)))
  have heN : ∀ t (h : t < c), eN t = e ⟨t, h⟩ := fun t h => by simp [eN, h]
  have hmono : ∀ a b, a < b → b < c → eN a < eN b := fun a b hab hb => by
    rw [heN a (by omega), heN b hb]; exact e.strictMono (by simp [Fin.lt_def, hab])
  have hlt : ∀ a, a < c → eN a < n - 1 := fun a ha => by rw [heN a ha]; exact hS _ (he _)
  have hang : ∀ a b, a < b → b < c → 0 < orient (x i₀) (x (q (eN a))) (x (q (eN b))) :=
    fun a b hab hb => hord _ _ (hmono a b hab hb) (hlt b hb)
  have hloc : ∀ a, a + 2 < c →
      0 < orient (x (q (eN a))) (x (q (eN (a + 1)))) (x (q (eN (a + 2)))) := by
    intro a ha
    have hn1 := nxt_orderEmb (S := S) rfl (t := a + 1) (by omega)
    have hn0 := nxt_orderEmb (S := S) rfl (t := a) (by omega)
    have hp := prv_of_nxt (he ⟨a, by omega⟩) (e.strictMono (by simp [Fin.lt_def])) hn0
    have := hnr (e ⟨a + 1, by omega⟩) (he _) ⟨e ⟨a, by omega⟩, he _, e.strictMono (by simp [Fin.lt_def])⟩
      ⟨e ⟨a + 2, by omega⟩, he _, e.strictMono (by simp [Fin.lt_def])⟩
    rw [hp, hn1] at this
    rwa [heN a (by omega), heN (a + 1) (by omega), heN (a + 2) (by omega)]
  have hconvQ := chain_convex (O := x i₀) (m := c) (fun t => x (q (eN t))) hang hloc
  have hV : StrictlyConvexSeq V := by
    intro i j k hij hjk
    have hij' := Fin.lt_def.mp hij
    have hjk' := Fin.lt_def.mp hjk
    have hk := k.isLt
    have hj0 : j.val ≠ 0 := by omega
    have hk0 : k.val ≠ 0 := by omega
    simp only [V, hj0, hk0, ↓reduceIte]
    split_ifs with hi0
    · exact hang _ _ (by omega) (by omega)
    · exact hconvQ _ _ _ (by omega) (by omega) (by omega)
  have hrange : insert (x i₀) ((fun a => x (q a)) '' (S : Set ℕ)) ⊆ Set.range V := by
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | ⟨a, ha, rfl⟩
    · exact ⟨0, by simp [V]⟩
    · have : a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ha
      obtain ⟨t, rfl⟩ := this
      refine ⟨⟨t.val + 1, by omega⟩, ?_⟩
      simp [V, heN t.val t.isLt]
  have hinj : Function.Injective x := fun i j h => by
    by_contra hne; exact distinct_of_noThree hx hn hne h
  -- the hull vertices are `i₀` and the `q a`, `a ∈ S`
  have hset : (Finset.univ.filter fun i => x i ∉ convexHull ℝ (x '' {j | j ≠ i})) =
      insert i₀ (S.image q) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hv
      by_contra hcon
      push Not at hcon
      obtain ⟨b, hb, rfl⟩ := hsurj i hcon.1
      have hbS : b ∉ S := fun h => hcon.2 b h rfl
      obtain ⟨u, w, hu, hw, hun, hwn, hmem⟩ := hrem b hb hbS
      apply hv
      refine convexHull_mono ?_ hmem
      intro z hz
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨i₀, (hq0 b hb).symm, rfl⟩
      · exact ⟨q u, q_ne hord hu hun hb, rfl⟩
      · exact ⟨q w, q_ne hord hw hwn hb, rfl⟩
    · intro hi
      have hB : x '' {j | j ≠ i} ⊆ convexHull ℝ (Set.range V) := by
        rintro _ ⟨j, -, rfl⟩
        exact convexHull_mono hrange (hhull j)
      have hvi : ∃ jv, V jv = x i := by
        rcases hi with rfl | ⟨a, ha, rfl⟩
        · exact ⟨0, by simp [V]⟩
        · obtain ⟨jv, hjv⟩ := hrange (Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩)
          exact ⟨jv, hjv⟩
      obtain ⟨jv, hjv⟩ := hvi
      have := hV.not_mem_convexHull (by omega) jv hB (by
        rw [hjv]; rintro ⟨j, hj, hji⟩; exact hj (hinj hji))
      rwa [hjv] at this
  unfold hullCount
  rw [hset, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_image, not_exists, not_and]
      exact fun a ha => hq0 a (hS a ha)),
    Finset.card_image_of_injOn (fun a ha b hb hab => by
      by_contra hne; exact q_ne hord hne (hS a ha) (hS b hb) hab)]

end Scan

section Scan

variable {n : ℕ} {x : Fin n → Point2D} {i₀ : Fin n} {q : ℕ → Fin n}

/-- **No reflex vertex means convex.** A polygon read in angular order around
`P` that turns left at each vertex turns left at every triple of its vertices
(`chain_convex` on the increasing enumeration of `S`). -/
theorem noReflex_convex (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1) (hnr : NoReflex x q S) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → 0 < orient (x (q a)) (x (q b)) (x (q c)) := by
  classical
  set m := S.card
  set e := S.orderEmbOfFin rfl
  have he : ∀ t : Fin m, e t ∈ S := fun t => S.orderEmbOfFin_mem rfl t
  let eN : ℕ → ℕ := fun t => if h : t < m then e ⟨t, h⟩ else 0
  have heN : ∀ t (h : t < m), eN t = e ⟨t, h⟩ := fun t h => by simp [eN, h]
  have hmono : ∀ a b, a < b → b < m → eN a < eN b := fun a b hab hb => by
    rw [heN a (by omega), heN b hb]; exact e.strictMono (by simp [Fin.lt_def, hab])
  have hlt : ∀ a, a < m → eN a < n - 1 := fun a ha => by rw [heN a ha]; exact hS _ (he _)
  have hang : ∀ a b, a < b → b < m → 0 < orient (x i₀) (x (q (eN a))) (x (q (eN b))) :=
    fun a b hab hb => hord _ _ (hmono a b hab hb) (hlt b hb)
  have hloc : ∀ a, a + 2 < m →
      0 < orient (x (q (eN a))) (x (q (eN (a + 1)))) (x (q (eN (a + 2)))) := by
    intro a ha
    have hn1 := nxt_orderEmb (S := S) rfl (t := a + 1) (by omega)
    have hn0 := nxt_orderEmb (S := S) rfl (t := a) (by omega)
    have hp := prv_of_nxt (he ⟨a, by omega⟩) (e.strictMono (by simp [Fin.lt_def])) hn0
    have := hnr (e ⟨a + 1, by omega⟩) (he _) ⟨e ⟨a, by omega⟩, he _, e.strictMono (by simp [Fin.lt_def])⟩
      ⟨e ⟨a + 2, by omega⟩, he _, e.strictMono (by simp [Fin.lt_def])⟩
    rw [hp, hn1] at this
    rwa [heN a (by omega), heN (a + 1) (by omega), heN (a + 2) (by omega)]
  have hconvQ := chain_convex (O := x i₀) (m := m) (fun t => x (q (eN t))) hang hloc
  have hr : ∀ d ∈ S, ∃ t : Fin m, e t = d := fun d hd => by
    have : d ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hd
    exact this
  intro a ha b hb c hc hab hbc
  obtain ⟨i, rfl⟩ := hr a ha
  obtain ⟨j, rfl⟩ := hr b hb
  obtain ⟨k, rfl⟩ := hr c hc
  have := hconvQ i j k (e.lt_iff_lt.mp hab) (e.lt_iff_lt.mp hbc) k.isLt
  rw [heN i i.isLt, heN j j.isLt, heN k k.isLt] at this
  exact this

/-- **The fan of a convex polygon is its convex hull.** For a polygon with no
reflex vertex and at least two vertices besides `P`, every point of the convex
hull of `P` and the vertices lies in a fan triangle. The hull is cut out by the
half-planes of the polygon's edges, and the fan triangle is found as the last
one whose first ray has the point on its left. -/
theorem fanCover_of_mem_hull
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1) (h2 : 2 ≤ S.card) (hnr : NoReflex x q S)
    {p : Point2D} (hp : p ∈ convexHull ℝ (insert (x i₀) ((fun a => x (q a)) '' (S : Set ℕ)))) :
    FanCover x i₀ q S p := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hs₀ : S.min' hne ∈ S := S.min'_mem hne
  have hl : S.max' hne ∈ S := S.max'_mem hne
  have hs₀l : S.min' hne < S.max' hne := S.min'_lt_max'_of_card (by omega)
  set s₀ := S.min' hne
  set l := S.max' hne
  have hconv := noReflex_convex hord hS hnr
  have hsub : ∀ {A B : Point2D}, 0 ≤ orient A B (x i₀) → (∀ a ∈ S, 0 ≤ orient A B (x (q a))) →
      0 ≤ orient A B p := by
    intro A B hP hQ
    refine convexHull_min ?_ (convex_left A B) hp
    rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact hP
    · exact hQ a ha
  -- the first ray, the last ray and the edges bound the hull
  have k1 : 0 ≤ orient (x i₀) (x (q s₀)) p := by
    refine hsub (by simp) fun a ha => ?_
    rcases (S.min'_le a ha).lt_or_eq with h | h
    · exact (hord _ _ h (hS a ha)).le
    · have e : x (q a) = x (q s₀) := by rw [← h]
      rw [e]; simp
  have k2 : 0 ≤ orient (x (q l)) (x i₀) p := by
    refine hsub (by simp) fun a ha => ?_
    rcases (S.le_max' a ha).lt_or_eq with h | h
    · rw [← orient_rotate]; exact (hord _ _ h (hS _ hl)).le
    · have e : x (q a) = x (q l) := by rw [h]
      rw [e]; simp
  have k3 : ∀ a ∈ S, a < l → 0 ≤ orient (x (q a)) (x (q (nxt S a))) p := by
    intro a ha hal
    obtain ⟨n1, n2, -, n4⟩ := nxt_spec hl hal
    refine hsub ?_ fun d hd => ?_
    · rw [orient_rotate]; exact (hord _ _ n2 (hS _ n1)).le
    rcases lt_trichotomy d a with h | rfl | h
    · rw [orient_rotate]; exact (hconv d hd a ha _ n1 h n2).le
    · simp
    · rcases (n4 d hd h).lt_or_eq with h' | h'
      · exact (hconv a ha _ n1 d hd n2 h').le
      · rw [← h']; simp
  -- the last vertex whose ray has `p` on its left
  set A := S.filter (fun a => a < l ∧ 0 ≤ orient (x i₀) (x (q a)) p)
  have hA : A.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, hs₀l, k1⟩⟩
  obtain ⟨haS, hal, hpa⟩ := Finset.mem_filter.mp (A.max'_mem hA)
  obtain ⟨n1, n2, n3, -⟩ := nxt_spec hl hal
  refine ⟨A.max' hA, haS, ⟨l, hl, hal⟩,
    (mem_tri_of_ccw (hord _ _ n2 (hS _ n1))).mpr ⟨hpa, k3 _ haS hal, ?_⟩⟩
  rcases n3.lt_or_eq with hlt | heq
  · have hnot : nxt S (A.max' hA) ∉ A := fun h => absurd (A.le_max' _ h) (not_le.mpr n2)
    have : orient (x i₀) (x (q (nxt S (A.max' hA)))) p < 0 := by
      by_contra hc; push Not at hc; exact hnot (Finset.mem_filter.mpr ⟨n1, hlt, hc⟩)
    have e : orient (x (q (nxt S (A.max' hA)))) (x i₀) p =
        -orient (x i₀) (x (q (nxt S (A.max' hA)))) p := by simp only [orient_def]; ring
    rw [e]; linarith
  · rw [heq]; exact k2

end Scan

/-- A counterclockwise triangle has three distinct vertices. -/
theorem ne_of_ccw {n : ℕ} {x : Fin n → Point2D} {t : Fin n × Fin n × Fin n}
    (h : 0 < orient (x t.1) (x t.2.1) (x t.2.2)) : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h <;> simp at h

/-- **Triangulation of a point set in general position.** For `n ≥ 3` points
with no three on a line and `h = hullCount x` hull vertices, there is a set `G`
of `2n − h − 2` index triples such that
* every triangle is counterclockwise (in particular non-degenerate),
* every input point is a vertex of some triangle,
* the interiors are pairwise disjoint,
* the triangles cover exactly the convex hull, and
* their areas add up to the Lebesgue measure of the convex hull.

Along the way, the hull has at least three vertices. -/
theorem exists_triangulation_complete {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) :
    3 ≤ hullCount x ∧ ∃ G : Finset (Fin n × Fin n × Fin n), G.card + hullCount x + 2 = 2 * n ∧
      (∀ t ∈ G, 0 < orient (x t.1) (x t.2.1) (x t.2.2)) ∧
      (∀ i, ∃ t ∈ G, i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ∧
      (G : Set (Fin n × Fin n × Fin n)).PairwiseDisjoint (fun t => interior (triOf x t).toSet) ∧
      (⋃ t ∈ G, (triOf x t).toSet) = convexHull ℝ (Set.range x) ∧
      ∑ t ∈ G, volume (triOf x t).toSet = volume (convexHull ℝ (Set.range x)) := by
  classical
  obtain ⟨i₀, q, inH, hq0, hord⟩ := exists_angular_order x hn hx
  have hlex : ∀ a, a < n - 1 → LexAfter (x i₀) (x (q a)) := fun a ha => inH (hq0 ha)
  have hq0' : ∀ a, a < n - 1 → q a ≠ i₀ := fun a ha => hq0 ha
  have hsurj : ∀ i, i ≠ i₀ → ∃ a, a < n - 1 ∧ q a = i := by
    have := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (n - 1))
      (t := Finset.univ.erase i₀) (fun a _ => q a)
      (fun a ha => Finset.mem_erase.mpr ⟨hq0' a (Finset.mem_range.mp ha), Finset.mem_univ _⟩)
      (fun a b ha hb h => by
        by_contra hne
        exact q_ne hord hne (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h)
      (by simp [Finset.card_erase_of_mem])
    intro i hi
    obtain ⟨a, ha, h⟩ := this i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    exact ⟨a, Finset.mem_range.mp ha, h.symm⟩
  set G₀ := (Finset.range (n - 2)).image fun a => (i₀, q a, q (a + 1))
  have hG₀ : G₀.card = n - 2 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [Prod.mk.injEq] at h
    by_contra hne
    exact q_ne hord hne (by omega) (by omega) h.2.1
  -- the fan triangles cover the fan
  have hcov₀ : ∀ p, FanCover x i₀ q (Finset.range (n - 1)) p → ∃ t ∈ G₀, p ∈ (triOf x t).toSet := by
    rintro p ⟨a, ha, ⟨c, hc, hac⟩, hpa⟩
    rw [Finset.mem_range] at ha hc
    rw [nxt_range (by omega)] at hpa
    exact ⟨_, Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩, hpa⟩
  obtain ⟨S', G', hsub, hGG, hinv, hcard, hrem, hnr, hcov⟩ :=
    scan hx hlex hord _ (Finset.range (n - 1)) G₀ rfl
      (fun a ha => Finset.mem_range.mp ha) (scanInv_fan hlex hord hq0' hsurj) hcov₀
  obtain ⟨hccw, hdisj, hfan, hhull⟩ := hinv
  have hS' : ∀ a ∈ S', a < n - 1 := fun a ha => Finset.mem_range.mp (hsub ha)
  -- the two ends are never removed
  have h0 : 0 ∈ S' := by
    by_contra h
    obtain ⟨-, ⟨c, -, hc⟩, -⟩ := hrem 0 (Finset.mem_range.mpr (by omega)) h
    omega
  have hlast : n - 2 ∈ S' := by
    by_contra h
    obtain ⟨-, -, ⟨c, hc, hc'⟩⟩ := hrem (n - 2) (Finset.mem_range.mpr (by omega)) h
    have := Finset.mem_range.mp hc
    omega
  have h2 : 2 ≤ S'.card := by
    have : ({0, n - 2} : Finset ℕ) ⊆ S' := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rwa [Finset.card_pair (by omega)] at this
  have hh := hullCount_eq hn hx hord hq0' hsurj hS' h2 hnr hhull
    (fun b hb hbS => (hrem b (Finset.mem_range.mpr hb) hbS).1)
  have hin : ∀ t ∈ G', (triOf x t).toSet ⊆ convexHull ℝ (Set.range x) := fun t _ =>
    convexHull_min (by
      intro p hp
      simp only [triOf, mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> exact subset_convexHull ℝ _ ⟨_, rfl⟩)
      (convex_convexHull ℝ _)
  have hunion : (⋃ t ∈ G', (triOf x t).toSet) = convexHull ℝ (Set.range x) := by
    refine subset_antisymm (iUnion₂_subset hin) fun p hp => ?_
    have hp' : p ∈ convexHull ℝ (insert (x i₀) ((fun a => x (q a)) '' (S' : Set ℕ))) :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact hhull i) (convex_convexHull ℝ _) hp
    obtain ⟨t, ht, hpt⟩ := hcov p (fanCover_of_mem_hull hord hS' h2 hnr hp')
    exact mem_iUnion₂.mpr ⟨t, ht, hpt⟩
  refine ⟨by omega, G', ?_, hccw, ?_, hdisj, hunion, ?_⟩
  · rw [hh]
    rw [Finset.card_range, hG₀] at hcard
    omega
  · -- every point is a vertex of a fan triangle
    intro i
    by_cases hi : i = i₀
    · exact ⟨_, hGG (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩), Or.inl hi⟩
    obtain ⟨a, ha, rfl⟩ := hsurj i hi
    rcases Nat.lt_or_ge a (n - 2) with h | h
    · exact ⟨_, hGG (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr h, rfl⟩), Or.inr (Or.inl rfl)⟩
    · refine ⟨_, hGG (Finset.mem_image.mpr ⟨n - 3, Finset.mem_range.mpr (by omega), rfl⟩),
        Or.inr (Or.inr ?_)⟩
      show q a = q (n - 3 + 1)
      congr 1; omega
  · refine le_antisymm (sum_volume_le G' (triOf x) hin hdisj) ?_
    rw [← hunion]
    exact measure_biUnion_finset_le G' _

/-- **The convex hull of `n ≥ 3` points in general position has at least three
vertices.** -/
theorem three_le_hullCount {n : ℕ} {x : Fin n → Point2D} (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    3 ≤ hullCount x :=
  (exists_triangulation_complete x hn hx).1

/-- **A triangulation with `2n − h − 2` triangles** (the weaker form used for
area bounds): distinct vertices, disjoint interiors, inside the convex hull. -/
theorem exists_triangulation {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    ∃ G : Finset (Fin n × Fin n × Fin n), G.card + hullCount x + 2 = 2 * n ∧
      (∀ t ∈ G, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
      (G : Set (Fin n × Fin n × Fin n)).PairwiseDisjoint (fun t => interior (triOf x t).toSet) ∧
      (∀ t ∈ G, (triOf x t).toSet ⊆ convexHull ℝ (Set.range x)) := by
  obtain ⟨-, G, hcard, hccw, -, hdisj, hunion, -⟩ := exists_triangulation_complete x hn hx
  exact ⟨G, hcard, fun t ht => ne_of_ccw (hccw t ht), hdisj, fun t ht => by
    rw [← hunion]; exact subset_iUnion₂ (s := fun t _ => (triOf x t).toSet) t ht⟩

/-- **A small triangle from the triangulation.** Among `n ≥ 3` points with no
three on a line and `h` hull vertices, some three span area at most the area
of their convex hull divided by `2n − h − 2`. -/
theorem exists_small_triangle_hull {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |orient (x i) (x j) (x k)| / 2 ≤
        (volume (convexHull ℝ (Set.range x))).toReal / (2 * n - hullCount x - 2 : ℕ) := by
  obtain ⟨G, hcard, hdist, hdisj, hsub⟩ := exists_triangulation x hn hx
  have hfin : volume (convexHull ℝ (Set.range x)) ≠ ⊤ :=
    ((Set.finite_range x).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  have hne : G.Nonempty := by
    rw [← Finset.card_pos]
    have : hullCount x ≤ n := by
      classical
      unfold hullCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  obtain ⟨t, ht, hk⟩ := exists_area_le G hne (fun t => triOf x t) hfin (fun t ht => hsub t ht)
    hdisj
  refine ⟨t.1, t.2.1, t.2.2, (hdist t ht).1, (hdist t ht).2.1, (hdist t ht).2.2, ?_⟩
  have : (G.card : ℝ) = (2 * n - hullCount x - 2 : ℕ) := by
    congr 1; omega
  rw [← this]
  simpa [triOf, Triangle.signedArea2] using hk

/-- **The hull vertices form a convex chain.** For `n ≥ 3` points with no three
on a line, the `h = hullCount x` hull vertices, suitably enumerated, are a
`ConvexChain`: a convex polygon in order. -/
theorem exists_hull_chain {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) :
    ∃ σ : Fin (hullCount x) → Fin n, Function.Injective σ ∧ ConvexChain (x ∘ σ) := by
  classical
  obtain ⟨i₀, q, inH, hq0, hord⟩ := exists_angular_order x hn hx
  have hlex : ∀ a, a < n - 1 → LexAfter (x i₀) (x (q a)) := fun a ha => inH (hq0 ha)
  have hq0' : ∀ a, a < n - 1 → q a ≠ i₀ := fun a ha => hq0 ha
  have hsurj : ∀ i, i ≠ i₀ → ∃ a, a < n - 1 ∧ q a = i := by
    have := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (n - 1))
      (t := Finset.univ.erase i₀) (fun a _ => q a)
      (fun a ha => Finset.mem_erase.mpr ⟨hq0' a (Finset.mem_range.mp ha), Finset.mem_univ _⟩)
      (fun a b ha hb h => by
        by_contra hne
        exact q_ne hord hne (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h)
      (by simp [Finset.card_erase_of_mem])
    intro i hi
    obtain ⟨a, ha, h⟩ := this i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    exact ⟨a, Finset.mem_range.mp ha, h.symm⟩
  set G₀ := (Finset.range (n - 2)).image fun a => (i₀, q a, q (a + 1))
  have hG₀ : G₀.card = n - 2 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [Prod.mk.injEq] at h
    by_contra hne
    exact q_ne hord hne (by omega) (by omega) h.2.1
  -- the fan triangles cover the fan
  have hcov₀ : ∀ p, FanCover x i₀ q (Finset.range (n - 1)) p → ∃ t ∈ G₀, p ∈ (triOf x t).toSet := by
    rintro p ⟨a, ha, ⟨c, hc, hac⟩, hpa⟩
    rw [Finset.mem_range] at ha hc
    rw [nxt_range (by omega)] at hpa
    exact ⟨_, Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩, hpa⟩
  obtain ⟨S', G', hsub, hGG, hinv, hcard, hrem, hnr, hcov⟩ :=
    scan hx hlex hord _ (Finset.range (n - 1)) G₀ rfl
      (fun a ha => Finset.mem_range.mp ha) (scanInv_fan hlex hord hq0' hsurj) hcov₀
  obtain ⟨hccw, hdisj, hfan, hhull⟩ := hinv
  have hS' : ∀ a ∈ S', a < n - 1 := fun a ha => Finset.mem_range.mp (hsub ha)
  -- the two ends are never removed
  have h0 : 0 ∈ S' := by
    by_contra h
    obtain ⟨-, ⟨c, -, hc⟩, -⟩ := hrem 0 (Finset.mem_range.mpr (by omega)) h
    omega
  have hlast : n - 2 ∈ S' := by
    by_contra h
    obtain ⟨-, -, ⟨c, hc, hc'⟩⟩ := hrem (n - 2) (Finset.mem_range.mpr (by omega)) h
    have := Finset.mem_range.mp hc
    omega
  have h2 : 2 ≤ S'.card := by
    have : ({0, n - 2} : Finset ℕ) ⊆ S' := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rwa [Finset.card_pair (by omega)] at this
  have hh := hullCount_eq hn hx hord hq0' hsurj hS' h2 hnr hhull
    (fun b hb hbS => (hrem b (Finset.mem_range.mpr hb) hbS).1)
  rw [hh]
  set m := S'.card with hm
  set e := S'.orderEmbOfFin hm.symm
  have he : ∀ t : Fin m, e t ∈ S' := fun t => S'.orderEmbOfFin_mem hm.symm t
  let σ : Fin (m + 1) → Fin n := fun k =>
    if h : k.val = 0 then i₀ else q (e ⟨k.val - 1, by have := k.isLt; omega⟩)
  have hσs : ∀ (a : ℕ) (ha : a < m), σ ⟨a + 1, by omega⟩ = q (e ⟨a, ha⟩) := by
    intro a ha; simp [σ]
  refine ⟨σ, ?_, ?_⟩
  · intro k l hkl
    simp only [σ] at hkl
    split_ifs at hkl with h1 h2 h2
    · exact Fin.ext (by omega)
    · exact absurd hkl.symm (hq0' _ (hS' _ (he _)))
    · exact absurd hkl (hq0' _ (hS' _ (he _)))
    · have : e ⟨k.val - 1, by have := k.isLt; omega⟩ = e ⟨l.val - 1, by have := l.isLt; omega⟩ := by
        by_contra hne
        exact q_ne hord hne (hS' _ (he _)) (hS' _ (he _)) hkl
      have := congrArg Fin.val (e.injective this)
      exact Fin.ext (by simp at this; omega)
  · refine ⟨⟨0, by omega⟩, fun a => if h : a + 1 < m + 1 then ⟨a + 1, h⟩ else ⟨0, by omega⟩,
      ?_, ?_, ?_⟩
    · intro a ha h
      simp only [show a + 1 < m + 1 by omega, ↓reduceDIte, Fin.mk.injEq] at h
      omega
    · intro a b hab hb
      simp only [Function.comp, show a + 1 < m + 1 by omega, show b + 1 < m + 1 by omega,
        ↓reduceDIte]
      rw [hσs a (by omega), hσs b (by omega)]
      simp only [σ, ↓reduceDIte]
      exact hord _ _ (e.strictMono (show (⟨a, by omega⟩ : Fin m) < ⟨b, by omega⟩ from hab))
        (hS' _ (he _))
    · intro a ha
      simp only [Function.comp, show a + 1 < m + 1 by omega, show a + 1 + 1 < m + 1 by omega,
        show a + 2 + 1 < m + 1 by omega, ↓reduceDIte]
      rw [hσs a (by omega), hσs (a + 1) (by omega), hσs (a + 2) (by omega)]
      exact noReflex_convex hord hS' hnr _ (he _) _ (he _) _ (he _)
        (e.strictMono (show (⟨a, by omega⟩ : Fin m) < ⟨a + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)))
        (e.strictMono (show (⟨a + 1, by omega⟩ : Fin m) < ⟨a + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)))

end LeapsInBounds.Proofs.HeilbronnHull
end

-- From LeanComputationalGeometry/Extremal/Heilbronn.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull.Heilbronn

open MeasureTheory Set

/-- The unit square `[0, 1]²`. -/
def unitSquare : Set Point2D := {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

/-- The triangle with vertices `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
def unitTriangle : Set Point2D := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

/-- `x` places `n` points in `K`, each three forming a triangle of area at least `a`. -/
def IsSpread {n : ℕ} (K : Set Point2D) (a : ℝ) (x : Fin n → Point2D) : Prop :=
  (∀ i, x i ∈ K) ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k → a ≤ heilbronnArea (x i) (x j) (x k)

/-- Whenever `n` points in `K` have each three forming a triangle of area at
least `b`, `b ≤ a`. -/
def UpperBound (K : Set Point2D) (n : ℕ) (a : ℝ) : Prop :=
  ∀ b, ∀ x : Fin n → Point2D, IsSpread K b x → b ≤ a

theorem unitTriangle_eq : unitTriangle = stdTriangle.toSet := by
  rw [stdTriangle_toSet]; rfl

theorem volume_unitSquare : volume unitSquare = 1 := volume_unitSquareSet

theorem volume_unitTriangle : volume unitTriangle = 1 / 2 := by
  rw [unitTriangle_eq, volume_stdTriangle]

theorem convex_unitSquare : Convex ℝ unitSquare := by
  intro p hp q hq a b ha hb hab
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, q4⟩ := hq
  simp only [unitSquare, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

theorem convex_unitTriangle : Convex ℝ unitTriangle := by
  rw [unitTriangle_eq]; exact convex_convexHull ℝ _

/-- A convex chain in the unit square, or in the triangle, has a triangle of
area at most `8 / n²` (an ear, from the L1 perimeter `≤ 4`). -/
theorem le_of_convexChain {K : Set Point2D} (hKsq : K ⊆ unitSquare) {n : ℕ} (hn : 3 ≤ n)
    {b : ℝ} {x : Fin n → Point2D} (h : IsSpread K b x) (hc : ConvexChain x) :
    b ≤ 8 / (n : ℝ) ^ 2 := by
  obtain ⟨i, j, k, hij, hik, hjk, hs⟩ := exists_small_triangle_of_convexChain hn hc
    (x₀ := 0) (y₀ := 0) (w := 1) (h := 1) (fun i => by
      obtain ⟨h1, h2, h3, h4⟩ := hKsq (h.1 i)
      exact ⟨h1, by simpa [Point2D.x] using h2, h3, by simpa [Point2D.y] using h4⟩)
  calc b ≤ heilbronnArea (x i) (x j) (x k) := h.2 i j k hij hjk hik
    _ = |orient (x i) (x j) (x k)| / 2 := heilbronnArea_eq_orient _ _ _
    _ ≤ (2 * (1 + 1)) ^ 2 / (2 * n ^ 2) := hs
    _ = 8 / (n : ℝ) ^ 2 := by ring

/-- **The hull-aware bound.** On a convex region `K` of finite measure, a
configuration of `n ≥ 3` points with every triangle of area at least `b > 0`
and `h` hull vertices has `b ≤ volume K / (2n − h − 2)`. For points in convex
position (`h = n`) this is the fan's `1/(n − 2)`; each point inside the hull
adds one more triangle. -/
theorem le_of_hullCount {K : Set Point2D} (hK : Convex ℝ K) (hfin : volume K ≠ ⊤) {n : ℕ}
    (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) {x : Fin n → Point2D} (h : IsSpread K b x) :
    b ≤ (volume K).toReal / (2 * n - hullCount x - 2 : ℕ) := by
  have hx : NoThreeCollinear x := fun i j k hij hik hjk h0 => by
    have := h.2 i j k hij hjk hik
    rw [heilbronnArea_eq_orient, h0, abs_zero, zero_div] at this
    linarith
  obtain ⟨i, j, k, hij, hik, hjk, hs⟩ := exists_small_triangle_hull x hn hx
  have hsub : convexHull ℝ (Set.range x) ⊆ K := convexHull_min (by rintro _ ⟨i, rfl⟩; exact h.1 i) hK
  have hmono : (volume (convexHull ℝ (Set.range x))).toReal ≤ (volume K).toReal :=
    ENNReal.toReal_mono hfin (measure_mono hsub)
  calc b ≤ heilbronnArea (x i) (x j) (x k) := h.2 i j k hij hjk hik
    _ = |orient (x i) (x j) (x k)| / 2 := heilbronnArea_eq_orient _ _ _
    _ ≤ _ := hs
    _ ≤ _ := div_le_div_of_nonneg_right hmono (Nat.cast_nonneg _)

end LeapsInBounds.Proofs.HeilbronnHull.Heilbronn
end

-- From LeanComputationalGeometry/Extremal/HeilbronnFour.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull.Heilbronn

open Set Point2D

/-- `|det(u, v)| ≤ N(u) N(v)` for the hexagonal norm
`N(a, b) = max(|a|, |b|, |a + b|)`, given as upper bounds `m`, `k`. -/
theorem abs_det_le_mul {a b c d m k : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ m) (hab : |a + b| ≤ m)
    (hc : |c| ≤ k) (hd : |d| ≤ k) (hcd : |c + d| ≤ k) : |a * d - b * c| ≤ m * k := by
  rw [abs_le] at *
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb; obtain ⟨hab1, hab2⟩ := hab
  obtain ⟨hc1, hc2⟩ := hc; obtain ⟨hd1, hd2⟩ := hd; obtain ⟨hcd1, hcd2⟩ := hcd
  have hm : 0 ≤ m := by linarith
  rcases le_total 0 c with hc0 | hc0 <;> rcases le_total 0 d with hd0 | hd0
  · constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ha2) hd0, mul_nonneg (sub_nonneg.2 hb2) hc0,
      mul_nonneg (by linarith : 0 ≤ m + a) hd0, mul_nonneg (by linarith : 0 ≤ m + b) hc0,
      mul_nonneg hm (sub_nonneg.2 hcd2)]
  · rcases le_total 0 (c + d) with hs | hs
    · have e : a * d - b * c = -(c + d) * b + d * (a + b) := by ring
      rw [e]
      constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.2 hb2), mul_nonneg hs (by linarith : 0 ≤ m + b),
        mul_nonneg (neg_nonneg.2 hd0) (sub_nonneg.2 hab2),
        mul_nonneg (neg_nonneg.2 hd0) (by linarith : 0 ≤ m + (a + b)), mul_nonneg hm (sub_nonneg.2 hc2)]
    · have e : a * d - b * c = a * (c + d) - c * (a + b) := by ring
      rw [e]
      constructor <;> nlinarith [mul_nonneg (neg_nonneg.2 hs) (sub_nonneg.2 ha2),
        mul_nonneg (neg_nonneg.2 hs) (by linarith : 0 ≤ m + a), mul_nonneg hc0 (sub_nonneg.2 hab2),
        mul_nonneg hc0 (by linarith : 0 ≤ m + (a + b)), mul_nonneg hm (by linarith : 0 ≤ k + d)]
  · rcases le_total 0 (c + d) with hs | hs
    · have e : a * d - b * c = a * (c + d) - c * (a + b) := by ring
      rw [e]
      constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.2 ha2), mul_nonneg hs (by linarith : 0 ≤ m + a),
        mul_nonneg (neg_nonneg.2 hc0) (sub_nonneg.2 hab2),
        mul_nonneg (neg_nonneg.2 hc0) (by linarith : 0 ≤ m + (a + b)), mul_nonneg hm (sub_nonneg.2 hd2)]
    · have e : a * d - b * c = -(c + d) * b + d * (a + b) := by ring
      rw [e]
      constructor <;> nlinarith [mul_nonneg (neg_nonneg.2 hs) (sub_nonneg.2 hb2),
        mul_nonneg (neg_nonneg.2 hs) (by linarith : 0 ≤ m + b), mul_nonneg hd0 (sub_nonneg.2 hab2),
        mul_nonneg hd0 (by linarith : 0 ≤ m + (a + b)), mul_nonneg hm (by linarith : 0 ≤ k + c)]
  · constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ha2) (neg_nonneg.2 hd0),
      mul_nonneg (sub_nonneg.2 hb2) (neg_nonneg.2 hc0), mul_nonneg (by linarith : 0 ≤ m + a) (neg_nonneg.2 hd0),
      mul_nonneg (by linarith : 0 ≤ m + b) (neg_nonneg.2 hc0), mul_nonneg hm (by linarith : 0 ≤ k + (c + d))]

end LeapsInBounds.Proofs.HeilbronnHull.Heilbronn
end

-- From LeanComputationalGeometry/Extremal/HeilbronnHull.lean
section

namespace LeapsInBounds.Proofs.HeilbronnHull.Heilbronn

open MeasureTheory Set Point2D Finset

/-- The hexagonal norm adapted to the triangle `(0,0), (1,0), (0,1)`. -/
noncomputable def hexn (u : Point2D) : ℝ := (|u.x| + |u.y| + |u.x + u.y|) / 2

theorem hexn_nonneg (u : Point2D) : 0 ≤ hexn u := by unfold hexn; positivity

theorem abs_cross_le_hexn (u v : Point2D) : |cross u v| ≤ hexn u * hexn v := by
  have key : ∀ a b : ℝ, |a| ≤ (|a| + |b| + |a + b|) / 2 ∧ |b| ≤ (|a| + |b| + |a + b|) / 2 ∧
      |a + b| ≤ (|a| + |b| + |a + b|) / 2 := by
    intro a b
    have h1 : |a| ≤ |a + b| + |b| := by
      have := abs_sub (a + b) b; simp only [add_sub_cancel_right] at this; exact this
    have h2 : |b| ≤ |a + b| + |a| := by
      have := abs_sub (a + b) a; simp only [add_sub_cancel_left] at this; exact this
    have h3 : |a + b| ≤ |a| + |b| := abs_add_le a b
    refine ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨a1, a2, a3⟩ := key u.x u.y
  obtain ⟨b1, b2, b3⟩ := key v.x v.y
  unfold cross hexn
  exact abs_det_le_mul a1 a2 a3 b1 b2 b3

/-- **A small ear for any norm-like length.** If `|det(u, v)| ≤ N(u) N(v)`, a
closed polygon with perimeter at most `L` in `N` has three consecutive vertices
spanning area at most `L² / (2 n²)`. -/
theorem exists_small_ear_of (N : Point2D → ℝ) (hN0 : ∀ u, 0 ≤ N u)
    (hN : ∀ u v, |cross u v| ≤ N u * N v) {n : ℕ} [NeZero n] (v : Fin n → Point2D) {L : ℝ}
    (hL : ∑ i, N (v (i + 1) - v i) ≤ L) :
    ∃ i : Fin n, |orient (v i) (v (i + 1)) (v (i + 1 + 1))| / 2 ≤ L ^ 2 / (2 * n ^ 2) := by
  set ℓ : Fin n → ℝ := fun i => N (v (i + 1) - v i)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hsum : ∑ i, (ℓ i + ℓ (i + 1)) ≤ 2 * L := by
    rw [sum_add_distrib]
    have : ∑ i, ℓ (i + 1) = ∑ i, ℓ i :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
    rw [this]; linarith
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin n)), ℓ i + ℓ (i + 1) ≤ 2 * L / n := by
    by_contra hcon
    push Not at hcon
    have : ∑ _i : Fin n, 2 * L / n < ∑ i, (ℓ i + ℓ (i + 1)) :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => hcon i (mem_univ _)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    field_simp at this
    linarith
  refine ⟨i, ?_⟩
  have hcross : orient (v i) (v (i + 1)) (v (i + 1 + 1)) =
      cross (v (i + 1) - v i) (v (i + 1 + 1) - v (i + 1)) := by
    simp only [orient_def, cross, x_sub, y_sub]; ring
  have h1 : |orient (v i) (v (i + 1)) (v (i + 1 + 1))| ≤ ℓ i * ℓ (i + 1) := by
    rw [hcross]; exact hN _ _
  have h2 : ℓ i * ℓ (i + 1) ≤ ((ℓ i + ℓ (i + 1)) / 2) ^ 2 := by
    nlinarith [sq_nonneg (ℓ i - ℓ (i + 1))]
  have hpos : 0 ≤ ℓ i + ℓ (i + 1) := add_nonneg (hN0 _) (hN0 _)
  have h3 : ((ℓ i + ℓ (i + 1)) / 2) ^ 2 ≤ (L / n) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ two_pos]
    calc ℓ i + ℓ (i + 1) ≤ 2 * L / n := hi
      _ = L / n * 2 := by ring
  calc |orient (v i) (v (i + 1)) (v (i + 1 + 1))| / 2 ≤ (L / n) ^ 2 / 2 := by linarith
    _ = L ^ 2 / (2 * n ^ 2) := by field_simp

/-- A convex polygon in the unit triangle has hexagonal perimeter at most 3. -/
theorem hexn_perimeter_le {n : ℕ} [NeZero n] {V : Fin n → Point2D} (hn : 3 ≤ n)
    (hV : StrictlyConvexSeq V) (hT : ∀ i, V i ∈ unitTriangle) :
    ∑ i, hexn (V (i + 1) - V i) ≤ 3 := by
  obtain ⟨s1, M1, h1, e1⟩ := sum_abs_lf_eq hn hV 1 0
  obtain ⟨s2, M2, h2, e2⟩ := sum_abs_lf_eq hn hV 0 1
  obtain ⟨s3, M3, h3, e3⟩ := sum_abs_lf_eq hn hV 1 1
  simp only [lf, one_mul, zero_mul, add_zero, zero_add] at h1 e1 h2 e2 h3 e3
  have hsum : ∑ i, hexn (V (i + 1) - V i) =
      ((∑ i, |(V (i + 1)).x - (V i).x|) + (∑ i, |(V (i + 1)).y - (V i).y|) +
        (∑ i, |((V (i + 1)).x + (V (i + 1)).y) - ((V i).x + (V i).y)|)) / 2 := by
    simp only [hexn, x_sub, y_sub, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf
  rw [hsum, e1, e2, e3]
  have mem : ∀ i, 0 ≤ (V i).x ∧ 0 ≤ (V i).y ∧ (V i).x + (V i).y ≤ 1 := fun i => by
    obtain ⟨a, b, c⟩ := hT i
    exact ⟨by simpa [Point2D.x] using a, by simpa [Point2D.y] using b,
      by simpa [Point2D.x, Point2D.y] using c⟩
  have := mem s1; have := mem M1; have := mem s2; have := mem M2; have := mem s3; have := mem M3
  linarith

/-- **A small ear of a convex chain in the unit triangle**: area at most
`9 / (2 n²)`. -/
theorem exists_small_triangle_of_convexChain_tri {n : ℕ} (hn : 3 ≤ n) {x : Fin n → Point2D}
    (hc : ConvexChain x) (hT : ∀ i, x i ∈ unitTriangle) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |orient (x i) (x j) (x k)| / 2 ≤ (3 : ℝ) ^ 2 / (2 * n ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨σ, hσ, hconv⟩ := hc.exists_seq hn
  obtain ⟨i, hi⟩ := exists_small_ear_of hexn hexn_nonneg abs_cross_le_hexn (x ∘ σ)
    (hexn_perimeter_le hn hconv fun i => hT (σ i))
  obtain ⟨d1, d2, d3⟩ := fin_three_consecutive hn i
  exact ⟨σ i, σ (i + 1), σ (i + 1 + 1), hσ.ne d1, hσ.ne d3, hσ.ne d2, hi⟩

theorem noThreeCollinear_of_spread {K : Set Point2D} {n : ℕ} {b : ℝ} (hb : 0 < b)
    {x : Fin n → Point2D} (h : IsSpread K b x) : NoThreeCollinear x :=
  fun i j k hij hik hjk h0 => by
    have := h.2 i j k hij hjk hik
    rw [heilbronnArea_eq_orient, h0, abs_zero, zero_div] at this
    linarith

theorem hullCount_le' {n : ℕ} (x : Fin n → Point2D) : hullCount x ≤ n := by
  classical
  unfold hullCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem IsSpread.comp {K : Set Point2D} {n m : ℕ} {b : ℝ} {x : Fin n → Point2D}
    (h : IsSpread K b x) {σ : Fin m → Fin n} (hσ : Function.Injective σ) :
    IsSpread K b (x ∘ σ) :=
  ⟨fun _ => h.1 _, fun _ _ _ hij hjk hik => h.2 _ _ _ (hσ.ne hij) (hσ.ne hjk) (hσ.ne hik)⟩

/-- **Both bounds in the square.** -/
theorem square_le_hull {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) {x : Fin n → Point2D}
    (h : IsSpread unitSquare b x) :
    3 ≤ hullCount x ∧ hullCount x ≤ n ∧ b ≤ 1 / (2 * n - hullCount x - 2 : ℕ) ∧
      b ≤ 8 / (hullCount x : ℝ) ^ 2 := by
  have hx := noThreeCollinear_of_spread hb h
  have h3 := three_le_hullCount hn hx
  refine ⟨h3, hullCount_le' x, ?_, ?_⟩
  · have := le_of_hullCount convex_unitSquare (by rw [volume_unitSquare]; simp) hn hb h
    rwa [volume_unitSquare, ENNReal.toReal_one] at this
  · obtain ⟨σ, hσ, hc⟩ := exists_hull_chain x hn hx
    exact le_of_convexChain subset_rfl h3 (h.comp hσ) hc

/-- **Both bounds in the triangle** (absolute areas; the triangle has area `1/2`). -/
theorem triangle_le_hull {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) {x : Fin n → Point2D}
    (h : IsSpread unitTriangle b x) :
    3 ≤ hullCount x ∧ hullCount x ≤ n ∧ b ≤ 1 / (2 * n - hullCount x - 2 : ℕ) / 2 ∧
      b ≤ 9 / (hullCount x : ℝ) ^ 2 / 2 := by
  have hx := noThreeCollinear_of_spread hb h
  have h3 := three_le_hullCount hn hx
  refine ⟨h3, hullCount_le' x, ?_, ?_⟩
  · have := le_of_hullCount convex_unitTriangle (by rw [volume_unitTriangle]; simp) hn hb h
    rw [volume_unitTriangle, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at this
    calc b ≤ 1 / 2 / (2 * n - hullCount x - 2 : ℕ) := this
      _ = _ := by ring
  · obtain ⟨σ, hσ, hc⟩ := exists_hull_chain x hn hx
    obtain ⟨i, j, k, hij, hik, hjk, hs⟩ :=
      exists_small_triangle_of_convexChain_tri h3 hc (fun i => h.1 (σ i))
    calc b ≤ heilbronnArea ((x ∘ σ) i) ((x ∘ σ) j) ((x ∘ σ) k) :=
          (h.comp hσ).2 i j k hij hjk hik
      _ = |orient ((x ∘ σ) i) ((x ∘ σ) j) ((x ∘ σ) k)| / 2 := heilbronnArea_eq_orient _ _ _
      _ ≤ _ := hs
      _ = _ := by ring

/-- The arithmetic step: `b ≤ 1/A` or `b ≤ c/h²`, with a finite check. -/
theorem le_of_check {b : ℝ} {A h p q c : ℕ} (hA : 0 < A) (hh : 0 < h) (hq : 0 < q)
    (h1 : b ≤ 1 / (A : ℝ)) (h2 : b ≤ c / (h : ℝ) ^ 2) (hc : q ≤ p * A ∨ c * q ≤ p * (h * h)) :
    b ≤ (p : ℝ) / q := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rcases hc with hc | hc
  · refine h1.trans ?_
    rw [div_le_div_iff₀ hA' hq']
    have : (q : ℝ) ≤ p * A := by exact_mod_cast hc
    linarith
  · refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) hq']
    have : (c : ℝ) * q ≤ p * (h * h) := by exact_mod_cast hc
    nlinarith

/-- **`H(n) ≤ p/q` from a finite check over the hull vertex count.** -/
theorem square_upperBound_hull {n : ℕ} (hn : 3 ≤ n) {p q : ℕ} (hq : 0 < q)
    (hcheck : ∀ h ∈ Finset.Icc 3 n, q ≤ p * (2 * n - h - 2) ∨ 8 * q ≤ p * (h * h)) :
    UpperBound unitSquare n ((p : ℝ) / q) := by
  intro b x hs
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans (by positivity)
  obtain ⟨h3, hle, h1, h2⟩ := square_le_hull hn hb hs
  exact le_of_check (by omega) (by omega) hq h1 (by exact_mod_cast h2)
    (hcheck _ (Finset.mem_Icc.mpr ⟨h3, hle⟩))

/-- **`Δ(n) ≤ p/q` from a finite check over the hull vertex count** (as a
fraction of the triangle's area). -/
theorem triangle_upperBound_hull {n : ℕ} (hn : 3 ≤ n) {p q : ℕ} (hq : 0 < q)
    (hcheck : ∀ h ∈ Finset.Icc 3 n, q ≤ p * (2 * n - h - 2) ∨ 9 * q ≤ p * (h * h)) :
    UpperBound unitTriangle n ((p : ℝ) / q / 2) := by
  intro b x hs
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans (by positivity)
  obtain ⟨h3, hle, h1, h2⟩ := triangle_le_hull hn hb hs
  have := le_of_check (b := 2 * b) (by omega) (by omega) hq (by linarith)
    (by push_cast at h2 ⊢; linarith) (hcheck _ (Finset.mem_Icc.mpr ⟨h3, hle⟩))
  linarith

end LeapsInBounds.Proofs.HeilbronnHull.Heilbronn
end

namespace LeapsInBounds.Proofs.HeilbronnHull

/-- A rational value as a `radical`. -/
theorem radical_nat (p q : ℕ) : LeapsInBounds.radical [((p : ℤ), 1)] q = (p : ℝ) / q := by
  simp [LeapsInBounds.radical]

/-- `H(n) ≤ p/q` in the trusted form, from the finite check. -/
theorem square_upper_of_check {n p q : ℕ} (hn : 3 ≤ n) (hq : 0 < q)
    (hcheck : ∀ h ∈ Finset.Icc 3 n, q ≤ p * (2 * n - h - 2) ∨ 8 * q ≤ p * (h * h)) :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound n [((p : ℤ), 1)] q := by
  unfold LeapsInBounds.Heilbronn.SquareRadicalUpperBound
  rw [radical_nat]
  exact Heilbronn.square_upperBound_hull hn hq hcheck

/-- `Δ(n) ≤ p/q` in the trusted form, from the finite check. -/
theorem triangle_upper_of_check {n p q : ℕ} (hn : 3 ≤ n) (hq : 0 < q)
    (hcheck : ∀ h ∈ Finset.Icc 3 n, q ≤ p * (2 * n - h - 2) ∨ 9 * q ≤ p * (h * h)) :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound n [((p : ℤ), 1)] q := by
  unfold LeapsInBounds.Heilbronn.TriangleRadicalUpperBound
  rw [radical_nat]
  exact Heilbronn.triangle_upperBound_hull hn hq hcheck

/-- `H(10) ≤ 1/10`. -/
theorem square_upper_10 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 10 [(1, 1)] 10 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(11) ≤ 1/11`. -/
theorem square_upper_11 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 11 [(1, 1)] 11 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(12) ≤ 2/25`. -/
theorem square_upper_12 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 12 [(2, 1)] 25 :=
  square_upper_of_check (p := 2) (by norm_num) (by norm_num) (by decide)

/-- `H(13) ≤ 1/14`. -/
theorem square_upper_13 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 13 [(1, 1)] 14 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(14) ≤ 8/121`. -/
theorem square_upper_14 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 14 [(8, 1)] 121 :=
  square_upper_of_check (p := 8) (by norm_num) (by norm_num) (by decide)

/-- `H(15) ≤ 1/17`. -/
theorem square_upper_15 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 15 [(1, 1)] 17 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(16) ≤ 1/18`. -/
theorem square_upper_16 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 16 [(1, 1)] 18 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(17) ≤ 1/20`. -/
theorem square_upper_17 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 17 [(1, 1)] 20 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(18) ≤ 8/169`. -/
theorem square_upper_18 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 18 [(8, 1)] 169 :=
  square_upper_of_check (p := 8) (by norm_num) (by norm_num) (by decide)

/-- `H(19) ≤ 1/23`. -/
theorem square_upper_19 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 19 [(1, 1)] 23 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(20) ≤ 2/49`. -/
theorem square_upper_20 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 20 [(2, 1)] 49 :=
  square_upper_of_check (p := 2) (by norm_num) (by norm_num) (by decide)

/-- `H(21) ≤ 1/26`. -/
theorem square_upper_21 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 21 [(1, 1)] 26 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(22) ≤ 1/28`. -/
theorem square_upper_22 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 22 [(1, 1)] 28 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(23) ≤ 1/29`. -/
theorem square_upper_23 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 23 [(1, 1)] 29 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(24) ≤ 1/31`. -/
theorem square_upper_24 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 24 [(1, 1)] 31 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(25) ≤ 1/32`. -/
theorem square_upper_25 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 25 [(1, 1)] 32 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(26) ≤ 1/34`. -/
theorem square_upper_26 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 26 [(1, 1)] 34 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(27) ≤ 1/36`. -/
theorem square_upper_27 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 27 [(1, 1)] 36 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(28) ≤ 1/37`. -/
theorem square_upper_28 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 28 [(1, 1)] 37 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(29) ≤ 1/39`. -/
theorem square_upper_29 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 29 [(1, 1)] 39 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(30) ≤ 2/81`. -/
theorem square_upper_30 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 30 [(2, 1)] 81 :=
  square_upper_of_check (p := 2) (by norm_num) (by norm_num) (by decide)

/-- `H(31) ≤ 1/42`. -/
theorem square_upper_31 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 31 [(1, 1)] 42 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(32) ≤ 1/44`. -/
theorem square_upper_32 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 32 [(1, 1)] 44 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(33) ≤ 8/361`. -/
theorem square_upper_33 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 33 [(8, 1)] 361 :=
  square_upper_of_check (p := 8) (by norm_num) (by norm_num) (by decide)

/-- `H(34) ≤ 1/47`. -/
theorem square_upper_34 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 34 [(1, 1)] 47 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(35) ≤ 1/49`. -/
theorem square_upper_35 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 35 [(1, 1)] 49 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `H(36) ≤ 1/50`. -/
theorem square_upper_36 : LeapsInBounds.Heilbronn.SquareRadicalUpperBound 36 [(1, 1)] 50 :=
  square_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(9) ≤ 1/8`. -/
theorem triangle_upper_9 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 9 [(1, 1)] 8 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(10) ≤ 1/9`. -/
theorem triangle_upper_10 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 10 [(1, 1)] 9 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(11) ≤ 1/11`. -/
theorem triangle_upper_11 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 11 [(1, 1)] 11 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(12) ≤ 1/12`. -/
theorem triangle_upper_12 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 12 [(1, 1)] 12 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(13) ≤ 9/121`. -/
theorem triangle_upper_13 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 13 [(9, 1)] 121 :=
  triangle_upper_of_check (p := 9) (by norm_num) (by norm_num) (by decide)

/-- `Δ(14) ≤ 1/15`. -/
theorem triangle_upper_14 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 14 [(1, 1)] 15 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(15) ≤ 1/16`. -/
theorem triangle_upper_15 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 15 [(1, 1)] 16 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(16) ≤ 1/18`. -/
theorem triangle_upper_16 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 16 [(1, 1)] 18 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(17) ≤ 1/19`. -/
theorem triangle_upper_17 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 17 [(1, 1)] 19 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(18) ≤ 1/21`. -/
theorem triangle_upper_18 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 18 [(1, 1)] 21 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(19) ≤ 1/22`. -/
theorem triangle_upper_19 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 19 [(1, 1)] 22 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(20) ≤ 1/24`. -/
theorem triangle_upper_20 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 20 [(1, 1)] 24 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(21) ≤ 1/25`. -/
theorem triangle_upper_21 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 21 [(1, 1)] 25 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(22) ≤ 1/27`. -/
theorem triangle_upper_22 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 22 [(1, 1)] 27 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(23) ≤ 9/256`. -/
theorem triangle_upper_23 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 23 [(9, 1)] 256 :=
  triangle_upper_of_check (p := 9) (by norm_num) (by norm_num) (by decide)

/-- `Δ(24) ≤ 1/30`. -/
theorem triangle_upper_24 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 24 [(1, 1)] 30 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(25) ≤ 1/32`. -/
theorem triangle_upper_25 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 25 [(1, 1)] 32 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(26) ≤ 1/33`. -/
theorem triangle_upper_26 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 26 [(1, 1)] 33 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(27) ≤ 1/35`. -/
theorem triangle_upper_27 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 27 [(1, 1)] 35 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(28) ≤ 1/36`. -/
theorem triangle_upper_28 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 28 [(1, 1)] 36 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(29) ≤ 1/38`. -/
theorem triangle_upper_29 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 29 [(1, 1)] 38 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(30) ≤ 1/40`. -/
theorem triangle_upper_30 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 30 [(1, 1)] 40 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(31) ≤ 1/41`. -/
theorem triangle_upper_31 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 31 [(1, 1)] 41 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(32) ≤ 1/43`. -/
theorem triangle_upper_32 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 32 [(1, 1)] 43 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(33) ≤ 9/400`. -/
theorem triangle_upper_33 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 33 [(9, 1)] 400 :=
  triangle_upper_of_check (p := 9) (by norm_num) (by norm_num) (by decide)

/-- `Δ(34) ≤ 1/46`. -/
theorem triangle_upper_34 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 34 [(1, 1)] 46 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(35) ≤ 1/48`. -/
theorem triangle_upper_35 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 35 [(1, 1)] 48 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(36) ≤ 1/49`. -/
theorem triangle_upper_36 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 36 [(1, 1)] 49 :=
  triangle_upper_of_check (p := 1) (by norm_num) (by norm_num) (by decide)

end LeapsInBounds.Proofs.HeilbronnHull

