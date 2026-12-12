module

public import LeapsInBounds.Proofs.U10.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace LeapsInBounds.Proofs.U10

open scoped ComplexConjugate

private noncomputable def disp (o x : Plane) : ℂ := ⟨x 0 - o 0, x 1 - o 1⟩

/-- Sixth power identifies the six radii of a regular hexagon. -/
public noncomputable def phase (o x : Plane) : ℂ := disp o x ^ 6

private lemma unit_iff {o x : Plane} : dist x o = 1 ↔ disp o x * conj (disp o x) = 1 := by
  have he := EuclideanSpace.dist_sq_eq x o
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at he
  constructor
  · intro h
    rw [h] at he
    apply Complex.ext
    · simp [disp, Complex.mul_re]
      nlinarith only [he]
    · simp [disp, Complex.mul_im]
      ring
  · intro h
    have hr := congrArg Complex.re h
    simp [disp, Complex.mul_re] at hr
    nlinarith only [he, hr, (dist_nonneg : 0 ≤ dist x o)]

private lemma disp_inj (o : Plane) : Function.Injective (disp o) := by
  intro x y h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  ext i
  fin_cases i
  · simpa [disp] using hr
  · simpa [disp] using hi

private lemma disp_ne {o x : Plane} (h : x ≠ o) : disp o x ≠ 0 := by
  intro hz
  apply h
  apply disp_inj o
  rw [hz]
  apply Complex.ext <;> simp [disp]

private lemma chord_product {o x y : Plane} (h : dist x y = 1) :
    (disp o x - disp o y) * (conj (disp o x) - conj (disp o y)) = 1 := by
  have he : disp y x = disp o x - disp o y := by
    apply Complex.ext <;> simp [disp]
  simpa only [he, map_sub] using (unit_iff.mp h)

public theorem phase_edge {o x y : Plane} (hx : dist x o = 1) (hy : dist y o = 1)
    (hxy : dist x y = 1) : phase o x = phase o y := by
  let z := disp o x
  let w := disp o y
  have hz : z * conj z = 1 := unit_iff.mp hx
  have hw : w * conj w = 1 := unit_iff.mp hy
  have hd : (z-w)*(conj z-conj w) = 1 := chord_product hxy
  have cross : z * conj w + w * conj z = 1 := by linear_combination hz + hw - hd
  have quad : z^2-z*w+w^2 = 0 := by
    linear_combination z*w*cross - z^2*hw - w^2*hz
  change z^6 = w^6
  linear_combination (z+w)*(z^3-w^3)*quad

private lemma roots {a b : ℂ} (h : a^6 = b^6) :
    a = b ∨ a = -b ∨ a^2+a*b+b^2 = 0 ∨ a^2-a*b+b^2 = 0 := by
  have hf : (a-b)*((a+b)*((a^2+a*b+b^2)*(a^2-a*b+b^2))) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  rcases mul_eq_zero.mp h with h | h
  · right; left; linear_combination h
  exact Or.inr (Or.inr (mul_eq_zero.mp h))

private lemma norm_sum {a b k : ℂ} (ha : a*conj a=1) (hb : b*conj b=1)
    (hq : a^2+b^2=k*(a*b)) : (a+b)*conj (a+b) = 2+k := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  apply mul_left_cancel₀ (mul_ne_zero ha0 hb0)
  rw [map_add]
  linear_combination b*(a+b)*ha + a*(a+b)*hb + hq

/-- The noncentral common unit neighbor of two unit radii is their vector sum.
If it is outside the center's neighbor set, its squared radius is three. -/
private lemma double_data {o x a b : Plane} (hne : x ≠ o) (hout : dist x o ≠ 1)
    (hab : a ≠ b) (ha : dist a o = 1) (hb : dist b o = 1)
    (hxa : dist x a = 1) (hxb : dist x b = 1) (hp : phase o a = phase o b) :
    disp o x * conj (disp o x) = 3 ∧ disp o x ^ 6 = -27 * phase o a := by
  let A := disp o a
  let B := disp o b
  let X := disp o x
  have hA : A*conj A=1 := unit_iff.mp ha
  have hB : B*conj B=1 := unit_iff.mp hb
  have hXA : (X-A)*(conj X-conj A)=1 := chord_product hxa
  have hXB : (X-B)*(conj X-conj B)=1 := chord_product hxb
  have diff : A-B ≠ 0 := sub_ne_zero.mpr ((disp_inj o).ne hab)
  have nx : X ≠ 0 := disp_ne hne
  have nc : conj X ≠ 0 := by simpa using nx
  have cross : (A-B)*((X-(A+B))*conj X)=0 := by
    linear_combination A*hXA - B*hXB + (X-A)*hA - (X-B)*hB
  have hx : X=A+B := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp cross).resolve_left diff)).resolve_right nc)
  have pp : A^6 = B^6 := hp
  rcases roots pp with eq | opp | q | q
  · exact (diff (sub_eq_zero.mpr eq)).elim
  · exact (nx (by rw [hx,opp]; ring)).elim
  · have hs := norm_sum (k:= -1) hA hB (by linear_combination q)
    apply False.elim
    apply hout
    apply unit_iff.mpr
    change X*conj X=1
    rw [hx]
    linear_combination hs
  · change X*conj X=3 ∧ X^6= -27*A^6
    rw [hx]
    constructor
    · have hs := norm_sum (k:=1) hA hB (by linear_combination q)
      linear_combination hs
    · linear_combination (28*A^4+34*A^3*B+21*A^2*B^2+7*A*B^3+B^4)*q

public theorem no_double_edge {o x y a b c d : Plane} (hxo : x ≠ o) (hyo : y ≠ o)
    (hx : dist x o ≠ 1) (hy : dist y o ≠ 1) (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist a o = 1) (hb : dist b o = 1) (hc : dist c o = 1) (hd : dist d o = 1)
    (hxa : dist x a = 1) (hxb : dist x b = 1) (hyc : dist y c = 1) (hyd : dist y d = 1)
    (pab : phase o a = phase o b) (pac : phase o a = phase o c) (pad : phase o a = phase o d) :
    dist x y ≠ 1 := by
  let X := disp o x
  let Y := disp o y
  obtain ⟨hr, hp⟩ := double_data hxo hx hab ha hb hxa hxb pab
  obtain ⟨hs, hq⟩ := double_data hyo hy hcd hc hd hyc hyd (pac.symm.trans pad)
  have r : X*conj X=3 := hr
  have s : Y*conj Y=3 := hs
  have same : X^6=Y^6 := hp.trans ((congrArg (fun z : ℂ => -27*z) pac).trans hq.symm)
  have nz : X*Y ≠ 0 := mul_ne_zero (disp_ne hxo) (disp_ne hyo)
  intro h
  have he : (X-Y)*(conj X-conj Y)=1 := chord_product h
  have cross : X*conj Y + Y*conj X = 5 := by linear_combination r+s-he
  have pol : 3*(X^2+Y^2)-5*X*Y=0 := by
    linear_combination X*Y*cross - X^2*s - Y^2*r
  apply nz
  rcases roots same with eq | opp | q | q
  · rw [eq] at pol ⊢
    linear_combination pol
  · rw [opp] at pol ⊢
    linear_combination -pol / 11
  · linear_combination (3*q-pol) / 8
  · linear_combination (3*q-pol) / 2

end LeapsInBounds.Proofs.U10
