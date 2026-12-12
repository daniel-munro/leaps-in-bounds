module

public import LeapsInBounds.Proofs.C7.Common
import Mathlib.Tactic.Positivity

namespace LeapsInBounds.Proofs.C7

/-- In a small box the quadratic errors on a contact are controlled by
the sum of the absolute coordinate displacements. -/
private theorem small_square {v : ℝ} (hv : |v| ≤ 1/100) : v^2 ≤ |v| / 100 := by
  have pos := mul_nonneg (abs_nonneg v) (sub_nonneg.mpr hv)
  nlinarith only [pos,sq_abs v]

private theorem axial {a u y v t : ℝ}
    (far : 4 < (2+a-u)^2+(y-v)^2) (err : (a-u)^2+(y-v)^2 ≤ 4*t) :
    u < a+t := by nlinarith only [far,err]

private theorem diagonal {a b y z t r : ℝ} (hr : r^2 = 3)
    (far : 4 < (r-(a+b))^2+(1+z-y)^2) (err : (a+b)^2+(z-y)^2 ≤ 4*t) :
    r*(a+b)+y < z+2*t := by nlinarith only [hr,far,err]

private theorem weaken {r a b y z t : ℝ} (lo : 3/2 ≤ r) (hi : r ≤ 2) (bt : 0 ≤ t)
    (ba : 0 ≤ a+t) (bb : 0 ≤ b) (h : r*(a+b)+y < z+2*t) :
    3*(a+b)/2+y < z+5*t/2 := by
  have prod := mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ a+b+t by linarith only [ba,bb])
  have rt := mul_nonneg (sub_nonneg.mpr hi) bt
  nlinarith only [h,prod,rt]

private theorem abs_upper {x t : ℝ} (ht : 0 ≤ t) (h : 0 ≤ x+t) : |x| ≤ x+2*t := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 600000 in
public theorem core_impossible {p : Fin 7 → Point} (h : Pattern p) (hc : Core p) : False := by
  let r := Real.sqrt 3
  let u := (p 6).1
  let v := (p 6).2
  let a := (p 0).1-2
  let y := (p 0).2
  let b := L-(p 1).1
  let z := (p 1).2-1
  let x := (p 2).1
  let c := (p 2).2-2
  let w := (p 3).1-1
  let d := L-(p 3).2
  let e := (p 4).1-2
  let f := (p 4).2-2
  have r2 : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have rpos : 0 ≤ r := Real.sqrt_nonneg _
  have rl : 3/2 ≤ r := by
    by_contra! small
    nlinarith only [r2,mul_pos (sub_pos.mpr small) (show 0 < 3/2+r by linarith only [rpos])]
  have rh : r ≤ 2 := by
    by_contra! big
    nlinarith only [r2,mul_pos (sub_pos.mpr big) (show 0 < r+2 by linarith only [rpos])]
  have lr : L = 2+r := rfl
  have O : p 6 = (u,v) := rfl
  have A : p 0 = (2+a,y) := Prod.ext (by dsimp [a]; ring) rfl
  have B : p 1 = (L-b,1+z) := Prod.ext (by dsimp [b]; ring) (by dsimp [z]; ring)
  have C : p 2 = (x,2+c) := Prod.ext rfl (by dsimp [c]; ring)
  have D : p 3 = (1+w,L-d) := Prod.ext (by dsimp [w]; ring) (by dsimp [d]; ring)
  have E : p 4 = (2+e,2+f) := Prod.ext (by dsimp [e]; ring) (by dsimp [f]; ring)
  obtain ⟨clA,clB,clC,clD,clE,clO⟩ := hc
  have cA : |a| ≤ 1/100 ∧ |y| ≤ 1/100 := by simpa [Close,a,y] using clA
  have cB : |b| ≤ 1/100 ∧ |z| ≤ 1/100 := by
    simpa [Close,b,z,abs_sub_comm L (p 1).1] using clB
  have cC : |x| ≤ 1/100 ∧ |c| ≤ 1/100 := by simpa [Close,x,c] using clC
  have cD : |w| ≤ 1/100 ∧ |d| ≤ 1/100 := by
    simpa [Close,w,d,abs_sub_comm L (p 3).2] using clD
  have cE : |e| ≤ 1/100 ∧ |f| ≤ 1/100 := by simpa [Close,e,f] using clE
  have cO : |u| ≤ 1/100 ∧ |v| ≤ 1/100 := by simpa [Close,u,v] using clO
  have hu : 0 ≤ u := h.p6.1.1
  have hv : 0 ≤ v := h.p6.2.1
  have hx : 0 ≤ x := h.p2.1.1
  have hy : 0 ≤ y := h.p0.2.1
  have hb : 0 ≤ b := sub_nonneg.mpr h.p1.1.2
  have hd : 0 ≤ d := sub_nonneg.mpr h.p3.2.2
  let t := (|u|+|v|+|a|+|y|+|b|+|z|+|x|+|c|+|w|+|d|+|e|+|f|)/200
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have mass : 200*t = u+v+|a|+y+b+|z|+x+|c|+|w|+d+|e|+|f| := by
    dsimp only [t]
    rw [abs_of_nonneg hu,abs_of_nonneg hv,abs_of_nonneg hx,abs_of_nonneg hy,
      abs_of_nonneg hb,abs_of_nonneg hd]
    ring
  let Q := u^2+v^2+a^2+y^2+b^2+z^2+x^2+c^2+w^2+d^2+e^2+f^2
  have qbound : Q ≤ 2*t := by
    dsimp only [Q,t]
    linarith only [small_square cA.1,small_square cA.2,small_square cB.1,small_square cB.2,
      small_square cC.1,small_square cC.2,small_square cD.1,small_square cD.2,
      small_square cE.1,small_square cE.2,small_square cO.1,small_square cO.2]
  have oaFar : 4 < (2+a-u)^2+(y-v)^2 := by
    have H := h.far 6 0 (by decide)
    rw [Far,O,A] at H
    exact lt_of_lt_of_eq H (by ring)
  have oaErr : (a-u)^2+(y-v)^2 ≤ 4*t := by
    have extra : 0 ≤ b^2+z^2+x^2+c^2+w^2+d^2+e^2+f^2 := by positivity
    dsimp only [Q] at qbound
    nlinarith only [qbound,extra,sq_nonneg (a+u),sq_nonneg (y+v)]
  have oa := axial oaFar oaErr
  have ocFar : 4 < (2+c-v)^2+(x-u)^2 := by
    have H := h.far 6 2 (by decide)
    rw [Far,O,C] at H
    exact lt_of_lt_of_eq H (by ring)
  have ocErr : (c-v)^2+(x-u)^2 ≤ 4*t := by
    have extra : 0 ≤ a^2+y^2+b^2+z^2+w^2+d^2+e^2+f^2 := by positivity
    dsimp only [Q] at qbound
    nlinarith only [qbound,extra,sq_nonneg (c+v),sq_nonneg (x+u)]
  have oc := axial ocFar ocErr
  have aeFar : 4 < (2+f-y)^2+(e-a)^2 := by
    have H := h.far 0 4 (by decide)
    rw [Far,A,E] at H
    exact lt_of_lt_of_eq H (by ring)
  have aeErr : (f-y)^2+(e-a)^2 ≤ 4*t := by
    have extra : 0 ≤ u^2+v^2+b^2+z^2+x^2+c^2+w^2+d^2 := by positivity
    dsimp only [Q] at qbound
    nlinarith only [qbound,extra,sq_nonneg (f+y),sq_nonneg (e+a)]
  have ae := axial aeFar aeErr
  have ceFar : 4 < (2+e-x)^2+(f-c)^2 := by
    have H := h.far 2 4 (by decide)
    rw [Far,C,E] at H
    exact lt_of_lt_of_eq H (by ring)
  have ceErr : (e-x)^2+(f-c)^2 ≤ 4*t := by
    have extra : 0 ≤ u^2+v^2+a^2+y^2+b^2+z^2+w^2+d^2 := by positivity
    dsimp only [Q] at qbound
    nlinarith only [qbound,extra,sq_nonneg (e+x),sq_nonneg (f+c)]
  have ce := axial ceFar ceErr
  have abFar : 4 < (r-(a+b))^2+(1+z-y)^2 := by
    have H := h.far 0 1 (by decide)
    rw [Far,A,B,lr] at H
    exact lt_of_lt_of_eq H (by ring)
  have abErr : (a+b)^2+(z-y)^2 ≤ 4*t := by
    have extra : 0 ≤ u^2+v^2+x^2+c^2+w^2+d^2+e^2+f^2 := by positivity
    dsimp only [Q] at qbound
    nlinarith only [qbound,extra,sq_nonneg (a-b),sq_nonneg (z+y)]
  have ab := diagonal r2 abFar abErr
  have beFar : 4 < (r-(e+b))^2+(1+f-z)^2 := by
    have H := h.far 1 4 (by decide)
    rw [Far,B,E,lr] at H
    exact lt_of_lt_of_eq H (by ring)
  have beErr : (e+b)^2+(f-z)^2 ≤ 4*t := by
    have extra : 0 ≤ u^2+v^2+a^2+y^2+x^2+c^2+w^2+d^2 := by positivity
    dsimp only [Q] at qbound
    nlinarith only [qbound,extra,sq_nonneg (e-b),sq_nonneg (f+z)]
  have be := diagonal r2 beFar beErr
  have cdFar : 4 < (r-(c+d))^2+(1+w-x)^2 := by
    have H := h.far 2 3 (by decide)
    rw [Far,C,D,lr] at H
    exact lt_of_lt_of_eq H (by ring)
  have cdErr : (c+d)^2+(w-x)^2 ≤ 4*t := by
    have extra : 0 ≤ u^2+v^2+a^2+y^2+b^2+z^2+e^2+f^2 := by positivity
    dsimp only [Q] at qbound
    nlinarith only [qbound,extra,sq_nonneg (c-d),sq_nonneg (w+x)]
  have cd := diagonal r2 cdFar cdErr
  have deFar : 4 < (r-(f+d))^2+(1+e-w)^2 := by
    have H := h.far 3 4 (by decide)
    rw [Far,D,E,lr] at H
    exact lt_of_lt_of_eq H (by ring)
  have deErr : (f+d)^2+(e-w)^2 ≤ 4*t := by
    have extra : 0 ≤ u^2+v^2+a^2+y^2+b^2+z^2+x^2+c^2 := by positivity
    dsimp only [Q] at qbound
    nlinarith only [qbound,extra,sq_nonneg (f-d),sq_nonneg (e+w)]
  have de := diagonal r2 deFar deErr
  have p := weaken rl rh ht (by linarith only [oa,hu]) hb ab
  have q := weaken rl rh ht (by linarith only [ce,hx]) hb be
  have m := weaken rl rh ht (by linarith only [oc,hv]) hd cd
  have n := weaken rl rh ht (by linarith only [ae,hy]) hd de
  have za : |z| ≤ f+12*t := by
    have zlo : 0 ≤ z+4*t := by linarith only [oa,hu,hy,hb,p]
    have zz := abs_upper (show 0 ≤ 4*t by linarith only [ht]) zlo
    linarith only [zz,q,ce,hx,hb,ht]
  have wa : |w| ≤ e+12*t := by
    have wlo : 0 ≤ w+4*t := by linarith only [oc,hv,hx,hd,m]
    have ww := abs_upper (show 0 ≤ 4*t by linarith only [ht]) wlo
    linarith only [ww,n,ae,hy,hd,ht]
  have aa := abs_upper ht (show 0 ≤ a+t by linarith only [oa,hu])
  have ca := abs_upper ht (show 0 ≤ c+t by linarith only [oc,hv])
  have ea := abs_upper ht (show 0 ≤ e+t by linarith only [ce,hx])
  have fa := abs_upper ht (show 0 ≤ f+t by linarith only [ae,hy])
  linarith only [mass,ht,hu,hv,hx,hy,hb,hd,oa,oc,ae,ce,p,q,m,n,za,wa,aa,ca,ea,fa]

end LeapsInBounds.Proofs.C7
