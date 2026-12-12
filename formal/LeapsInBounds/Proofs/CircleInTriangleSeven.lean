module

public import LeapsInBounds.Proofs.CircleInTriangleBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Seven unit disks in an equilateral triangle

The bound is due to Melissen (1993). Use three corner sectors of
radius two, then classify the other centers by a closest side.
In the coordinates given by distances to the three sides, two centers
in any one of these six regions would be less than two apart if
the side of the outer triangle were less than 2 + 4√3.
-/

namespace LeapsInBounds.Proofs.CircleInTriangleSeven
open LeapsInBounds CircleInTriangle CircleInTriangleBasic

/-- The two side distances u and v give squared distance
4(u² + uv + v²)/3 to the vertex where those sides meet. -/
private def Corner (u v : ℝ) : Prop := u^2 + u*v + v^2 < 3

private def Side (u v w : ℝ) : Prop :=
  u ≤ v ∧ u ≤ w ∧ ¬ Corner u v ∧ ¬ Corner w u

private lemma corner_small {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') (hp : u^2 + u*v + v^2 < 3)
    (hq : u'^2 + u'*v' + v'^2 < 3) :
    (u-u')^2 + (u-u')*(v-v') + (v-v')^2 < 3 := by
  have square_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha (ha.trans hab))]
  have ordered {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
      (hp' : a^2 + a*b + b^2 < 3) (hq' : c^2 + c*d + d^2 < 3) (hca : c ≤ a) :
      (a-c)^2 + (a-c)*(b-d) + (b-d)^2 < 3 := by
    have hx : 0 ≤ a-c := sub_nonneg.mpr hca
    have hxa : a-c ≤ a := by linarith
    have hxx := square_le hx hxa
    rcases le_total d b with hdb | hbd
    · have hy : 0 ≤ b-d := sub_nonneg.mpr hdb
      have hyb : b-d ≤ b := by linarith
      have hxy := mul_le_mul hxa hyb hy ha
      linarith only [hxx, hxy, square_le hy hyb, hp']
    · have hy : 0 ≤ d-b := sub_nonneg.mpr hbd
      have hyy := square_le hy (show d-b ≤ d by linarith)
      rcases le_total (a-c) (d-b) with hxy | hyx
      · nlinarith only [mul_nonneg hx (sub_nonneg.mpr hxy), hyy,
          sq_nonneg c, mul_nonneg hc hd, hq']
      · nlinarith only [mul_nonneg hy (sub_nonneg.mpr hyx), hxx,
          sq_nonneg b, mul_nonneg ha hb, hp']
  rcases le_total u' u with h | h
  · exact ordered hu hv hu' hv' hp hq h
  · nlinarith only [ordered hu' hv' hu hv hq hp h]

private lemma near_corner {u v w U V W : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 0 ≤ U) (hv' : 0 ≤ V) (hs : u + v + w = U + V + W)
    (hp : Corner u v) (hq : Corner U V) :
    (u-U)^2 + (v-V)^2 + (w-W)^2 < 6 := by
  have hw : w - W = -((u-U) + (v-V)) := by linarith
  rw [hw]
  linarith [corner_small hu hv hu' hv' hp hq]

/-- Along a chord of the ellipse x² + 3y² = 12 from height 0 to height 1. -/
private lemma chord {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (2*√3 - (2*√3-3)*y)^2 + 3*y^2 ≤ 12 := by
  have h : (2*√3-3)^2 + 3 = 4*√3*(2*√3-3) := by
    linarith only [sqrt3_mul_self]
  have hpos : 0 ≤ (2*√3-3)^2 + 3 := by linarith [sq_nonneg (2*√3-3)]
  linarith only [sqrt3_mul_self, congrArg (fun z : ℝ => z*y) h,
    mul_nonneg hpos (mul_nonneg hy (sub_nonneg.mpr hy'))]

/-- With u the nearest side distance, x = 2v+u measures horizontal
distance from a vertex in units of 1/√3. Being outside the vertex
sector and inside the angle bisector implies two linear lower bounds. -/
private lemma edge_bounds {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (out : 3 ≤ u^2 + u*v + v^2) :
    2*√3 - (2*√3-3)*u ≤ 2*v+u ∧ 3 + (2*√3-3)*(u-1) ≤ 2*v+u := by
  have h₀ : 0 ≤ 2*√3-3 := by nlinarith [sqrt3_mul_self, sqrt3_pos]
  have h₁ : 2*√3-3 ≤ 3 := by nlinarith [sqrt3_mul_self]
  rcases le_total u 1 with h | h
  · have ok : 2*√3 - (2*√3-3)*u ≤ 2*v+u := by
      by_contra! hbad
      have prod := mul_pos (sub_pos.mpr hbad)
        (show 0 < (2*√3 - (2*√3-3)*u) + (2*v+u) by linarith only [hbad,hv,hu])
      linarith only [prod, chord hu h, out]
    exact ⟨ok, by linarith only [ok, mul_nonneg h₀ (sub_nonneg.mpr h)]⟩
  · exact ⟨by linarith only [hv, h, mul_nonneg h₀ (sub_nonneg.mpr h)],
      by linarith only [hv, mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)]⟩

private lemma between_sq {x b : ℝ} (l : -x < b) (r : x < b) : x^2 < b^2 := by
  linarith only [mul_pos (sub_pos.mpr l) (sub_pos.mpr r)]

/-- Bound the horizontal displacement by two affine functions of the
vertical displacement. They meet at a vertical displacement of one. -/
private lemma ordered_side {u v w U V W : ℝ} (hu : 0 ≤ u) (du : u ≤ U)
    (hs : u + v + w = U + V + W) (ht : u + v + w < 3 + √3)
    (hp : Side u v w) (hq : Side U V W) :
    (u-U)^2 + (v-V)^2 + (w-W)^2 < 6 := by
  obtain ⟨hv, hw, hv₀, hw₀⟩ := hp
  obtain ⟨hV, hW, hV₀, hW₀⟩ := hq
  unfold Corner at hv₀ hw₀ hV₀ hW₀
  have left := (edge_bounds hu hv (le_of_not_gt hv₀)).1
  have right := (edge_bounds hu hw (by linarith only [le_of_not_gt hw₀])).1
  have left' := (edge_bounds (hu.trans du) hV (le_of_not_gt hV₀)).2
  have right' := (edge_bounds (hu.trans du) hW (by linarith only [le_of_not_gt hW₀])).2
  let x := (2*v+u) - (2*V+U)
  have short : x^2 + 3*(U-u)^2 < 12 := by
    rcases le_total (U-u) 1 with h | h
    · have hsq : x^2 < (2*√3 - (2*√3-3)*(U-u))^2 := by
        apply between_sq <;> unfold x <;> linarith only [left,right,left',right',hs,ht]
      linarith only [hsq, chord (sub_nonneg.mpr du) h]
    · have k : 0 ≤ 3 - (2*√3-3) := by
        linarith only [sqrt3_mul_self, sq_nonneg (√3 - 1)]
      have hsq : x^2 < (6-3*(U-u))^2 := by
        apply between_sq <;> unfold x <;>
          linarith only [left,right,hs,ht,hV,hW,mul_nonneg k hu]
      have h' : U-u ≤ 2 := by linarith only [hV,hW,hu,hs,ht,k]
      linarith only [hsq,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  have he : w-W = -(u-U) - (v-V) := by linarith only [hs]
  rw [he]
  unfold x at short
  linarith only [short]

private lemma near_side {u v w U V W : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ U)
    (hs : u + v + w = U + V + W) (ht : u + v + w < 3 + √3)
    (hp : Side u v w) (hq : Side U V W) :
    (u-U)^2 + (v-V)^2 + (w-W)^2 < 6 := by
  rcases le_total u U with h | h
  · exact ordered_side hu h hs ht hp hq
  · linarith only [ordered_side hu' h hs.symm (hs ▸ ht) hq hp]

private def piece (u v w : ℝ) (i : Fin 6) : Prop :=
  ![Corner u v, Corner v w, Corner w u, Side u v w, Side v w u, Side w u v] i

private lemma piece_exists (u v w : ℝ) : ∃ i : Fin 6, piece u v w i := by
  by_cases a : Corner u v
  · exact ⟨0,a⟩
  by_cases b : Corner v w
  · exact ⟨1,b⟩
  by_cases c : Corner w u
  · exact ⟨2,c⟩
  by_cases uv : u ≤ v
  · by_cases uw : u ≤ w
    · exact ⟨3,⟨uv,uw,a,c⟩⟩
    · exact ⟨5,⟨le_of_not_ge uw,by linarith,c,b⟩⟩
  · by_cases vw : v ≤ w
    · exact ⟨4,⟨vw,le_of_not_ge uv,b,a⟩⟩
    · exact ⟨5,⟨by linarith,le_of_not_ge vw,c,b⟩⟩

private lemma near_piece {u v w U V W : ℝ} {i : Fin 6}
    (hn : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w) (hN : 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ W)
    (hs : u+v+w = U+V+W) (ht : u+v+w < 3+√3)
    (hp : piece u v w i) (hq : piece U V W i) :
    (u-U)^2 + (v-V)^2 + (w-W)^2 < 6 := by
  have six : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide
  rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact near_corner hn.1 hn.2.1 hN.1 hN.2.1 hs hp hq
  · have h := near_corner hn.2.1 hn.2.2 hN.2.1 hN.2.2
        (show v+w+u = V+W+U by linarith only [hs]) hp hq
    linarith only [h]
  · have h := near_corner hn.2.2 hn.1 hN.2.2 hN.1
        (show w+u+v = W+U+V by linarith only [hs]) hp hq
    linarith only [h]
  · exact near_side hn.1 hN.1 hs ht hp hq
  · have h := near_side hn.2.1 hN.2.1 (show v+w+u = V+W+U by linarith only [hs])
        (show v+w+u < 3+√3 by linarith only [ht]) hp hq
    linarith only [h]
  · have h := near_side hn.2.2 hN.2.2 (show w+u+v = W+U+V by linarith only [hs])
        (show w+u+v < 3+√3 by linarith only [ht]) hp hq
    linarith only [h]

public theorem lower : RadicalLowerBound 7 [(2,1),(4,3)] 1 := by
  intro s p pack
  norm_num [radical]
  suffices hh : 3 + √3 ≤ h s by
    have bound : √3 * (1 + √3) ≤ h s := by nlinarith only [sqrt3_mul_self,hh]
    linarith only [le_side bound]
  by_contra! short
  choose labels assigned using fun i : Fin 7 => piece_exists (a (p i)) (b (p i)) (c s (p i))
  have inj : Function.Injective labels := by
    intro i j eq
    by_contra ne
    have pi := assigned i
    rw [eq] at pi
    have close := near_piece (nonneg (pack.2.1 i)) (nonneg (pack.2.1 j))
      (by rw [a_add_b_add_c,a_add_b_add_c]) (by rwa [a_add_b_add_c]) pi (assigned j)
    have far := four_le_dist_sq pack ne
    rw [dist_sq s] at far
    linarith only [close,far]
  have count := Fintype.card_le_of_injective labels inj
  norm_num at count

end LeapsInBounds.Proofs.CircleInTriangleSeven
