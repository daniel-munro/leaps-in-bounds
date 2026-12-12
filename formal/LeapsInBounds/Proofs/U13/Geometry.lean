module

public import LeapsInBounds.Proofs.U13.Common
import all LeapsInBounds.Proofs.U10.Hexagon
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace LeapsInBounds.Proofs.U13

open Finset LeapsInBounds.Proofs.U10
open scoped ComplexConjugate

private theorem supports {s : Finset Plane} {o x a : Plane} (hx : x ∈ doubles s o)
    (ha : a ∈ near x (near o s)) :
    ∃ b ∈ near x (near o s), a ≠ b ∧ near x (near o s) = {a,b} := by
  classical
  obtain ⟨p,q,hpq,eq⟩ := card_eq_two.mp (mem_doubles.mp hx).2
  rw [eq] at ha ⊢
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨q, by simp, hpq, rfl⟩
  · exact ⟨p, by simp, hpq.symm, by ext t; simp [or_comm]⟩

private theorem radius {s : Finset Plane} {o x a : Plane} (h : a ∈ near x (near o s)) :
    dist a o = 1 := (dist_comm _ _).trans (mem_near.mp (mem_near.mp h).1).2

private theorem pure_data {s : Finset Plane} {o x a : Plane} (hx : x ∈ doubles s o)
    (hp : Pure s o x) (ha : a ∈ near x (near o s)) :
    disp o x * conj (disp o x) = 3 ∧ disp o x ^ 6 = -27 * phase o a := by
  obtain ⟨p,hp',q,hq,pq,phase_eq⟩ := hp
  have hout := mem_outside.mp (mem_doubles.mp hx).1
  obtain ⟨hr,he⟩ := double_data hout.1.1 (by simpa only [dist_comm x o] using hout.2) pq
    (radius hp') (radius hq) (mem_near.mp hp').2 (mem_near.mp hq).2 phase_eq
  obtain ⟨b,hb,pb,hset⟩ := supports hx hp'
  rw [hset] at ha hq
  simp only [mem_insert,mem_singleton] at ha hq
  have qb := hq.resolve_left pq.symm
  rcases ha with e | e
  · subst a; exact ⟨hr,he⟩
  · have aq := e.trans qb.symm
    rw [aq,← phase_eq]
    exact ⟨hr,he⟩

private abbrev normProd (t : ℂ) := t * conj t

private theorem not_four {s : Finset Plane} {o y a : Plane} (hy : y ∈ doubles s o)
    (ha : a ∈ near y (near o s)) : normProd (disp o y) ≠ 4 := by
  intro four
  obtain ⟨b,hb,ab,-⟩ := supports hy ha
  have midpoint {e : Plane} (h : e ∈ near y (near o s)) :
      disp o y = 2*disp o e := by
    let Y := disp o y
    let E := disp o e
    have hu : E*conj E=1 := unit_iff.mp (radius h)
    have he : (Y-E)*(conj Y-conj E)=1 := chord_product (mem_near.mp h).2
    have hr : Y*conj Y=4 := four
    have hz : (Y-2*E)*conj (Y-2*E)=0 := by
      rw [map_sub,map_mul]
      simp only [map_ofNat]
      linear_combination 2*he + 2*hu - hr
    rcases mul_eq_zero.mp hz with hz | hz
    · exact sub_eq_zero.mp hz
    · have h := congrArg (fun v : ℂ => conj v) hz
      exact sub_eq_zero.mp (by simpa only [Complex.conj_conj, map_zero] using h)
  apply ab
  apply disp_inj o
  have e := (midpoint ha).symm.trans (midpoint hb)
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) e

private theorem rotate_norm (t a : ℂ) (ha : normProd a = 1) :
    normProd (t*conj a) = normProd t := by
  change a*conj a=1 at ha
  change (t*conj a)*conj (t*conj a) = t*conj t
  rw [map_mul]
  simp only [Complex.conj_conj]
  linear_combination (t*conj t)*ha

private theorem real_sq {t : ℂ} {n : ℝ} (h : normProd t = (n:ℂ)) :
    t.re^2+t.im^2=n := by
  have he := congrArg Complex.re h
  simp [normProd,Complex.mul_re] at he
  nlinarith only [he]

/-- Rotate a shared support to 1. The possible real parts of a pure double
are 0 and ±3/2. Two unit-chord equations then force the other squared
radius to be 1 or 4, both excluded for a double. -/
private theorem impossible_rotated {T V : ℂ} (ht : normProd T=3) (phaseT : T^6 = -27)
    (hva : normProd (V-1)=1) (htv : normProd (T-V)=1) :
    normProd V=1 ∨ normProd V=4 := by
  have tn : T≠0 := by intro e; simp [normProd,e] at ht
  have cubes : T^3+conj (T^3)=0 := by
    apply (mul_eq_zero.mp (show T^3*(T^3+conj (T^3))=0 from by
      rw [map_pow]
      calc
        T^3*(T^3+conj T^3) = T^6+(T*conj T)^3 := by ring
        _ = 0 := by rw [phaseT,show T*conj T=3 from ht]; norm_num)).resolve_left
    exact pow_ne_zero _ tn
  have re3 := congrArg Complex.re cubes
  simp [pow_succ,Complex.mul_re,Complex.mul_im] at re3
  let p:=T.re; let q:=T.im; let r:=V.re; let t:=V.im
  have pq : p^2+q^2=3 := real_sq (n:=3) (by simpa using ht)
  have cubic : p^3-3*p*q^2=0 := by
    dsimp [p,q]; nlinarith only [re3]
  have cases : p*((2*p-3)*(2*p+3))=0 := by linear_combination cubic+3*p*pq
  have e₁ := real_sq (n:=1) (by simpa using hva : normProd (V-1)=(1:ℝ))
  have e₂ := real_sq (n:=1) (by simpa using htv : normProd (T-V)=(1:ℝ))
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero] at e₁ e₂
  have rs : r^2+t^2=2*r := by
    dsimp [r,t]; nlinarith only [e₁]
  have dot : 2+2*(1-p)*r=2*q*t := by
    change (p-r)^2+(q-t)^2=1 at e₂
    nlinarith only [pq,rs,e₂]
  have discr : (2+2*(1-p)*r)^2=4*(3-p^2)*(2*r-r^2) := by
    rw [dot,show 3-p^2=q^2 by linarith,show 2*r-r^2=t^2 by linarith]
    ring
  have possibilities : 2*r=1 ∨ 2*r=4 := by
    rcases mul_eq_zero.mp cases with zero | signs
    · rw [zero] at discr
      left
      have h : (2*r-1)*(2*r-1)=0 := by nlinarith only [discr]
      rcases mul_eq_zero.mp h with h | h <;> linarith
    rcases mul_eq_zero.mp signs with pos | neg
    · have h : p=3/2 := by linarith
      rw [h] at discr
      have hh : (2*r-1)*(2*r-4)=0 := by nlinarith only [discr]
      rcases mul_eq_zero.mp hh with h | h <;> [left;right] <;> linarith
    · have h : p= -(3/2) := by linarith
      rw [h] at discr
      exfalso
      nlinarith only [discr,rs,sq_nonneg r,sq_nonneg t]
  have norm_cast : normProd V = ((r^2+t^2 : ℝ):ℂ) := by
    apply Complex.ext
    · simp only [normProd,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,r,t]
      ring
    · simp only [normProd,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_im]
      ring
  rw [norm_cast,rs]
  rcases possibilities with h | h <;> rw [h] <;> norm_num

public theorem adjacent_pure {s : Finset Plane} {o x y a : Plane} (hx : x ∈ doubles s o)
    (hy : y ∈ doubles s o) (hp : Pure s o x) (hxy : dist x y = 1)
    (ha : a ∈ near y (near o s)) : ∀ b ∈ near x (near o s), phase o a ≠ phase o b := by
  intro b hb he
  let A := disp o a
  let X := disp o x
  let Y := disp o y
  have hA : normProd A=1 := unit_iff.mp (radius ha)
  obtain ⟨hr,hs⟩ := pure_data hx hp hb
  have hX : normProd (X*conj A)=3 := (rotate_norm X A hA).trans hr
  have hh : X^6= -27*A^6 := hs.trans (congrArg (fun t : ℂ => -27*t) he.symm)
  have hT : (X*conj A)^6= -27 := by
    calc
      (X*conj A)^6 = X^6*(conj A)^6 := mul_pow _ _ _
      _ = -27*(A*conj A)^6 := by rw [hh]; ring
      _ = -27 := by rw [show A*conj A=1 from hA]; norm_num
  have chord {i j : Plane} (h : dist i j=1) :
      normProd ((disp o i - disp o j)*conj A)=1 := by
    rw [rotate_norm _ _ hA]
    simpa [normProd,map_sub] using (chord_product (o:=o) h)
  have hv : normProd (Y*conj A-1)=1 := by
    have h : normProd ((Y-A)*conj A)=1 := chord (mem_near.mp ha).2
    rwa [sub_mul,show A*conj A=1 from hA] at h
  have hc : normProd (X*conj A-Y*conj A)=1 := by
    simpa only [sub_mul,X,Y] using chord hxy
  have out := mem_outside.mp (mem_doubles.mp hy).1
  rcases impossible_rotated hX hT hv hc with e | e
  · rw [rotate_norm _ _ hA] at e
    exact out.2 ((dist_comm _ _).trans (unit_iff.mpr e))
  · exact not_four hy ha ((rotate_norm Y A hA).symm.trans e)

private theorem chord_three {o x y : Plane} (hx : normProd (disp o x)=3)
    (hy : normProd (disp o y)=3) (h : dist x y=1) :
    3*((disp o x)^2+(disp o y)^2)-5*disp o x*disp o y=0 := by
  let X:=disp o x; let Y:=disp o y
  have he : (X-Y)*(conj X-conj Y)=1 := chord_product h
  have r : X*conj X=3 := hx
  have s : Y*conj Y=3 := hy
  have cross : X*conj Y+Y*conj X=5 := by linear_combination r+s-he
  change 3*(X^2+Y^2)-5*X*Y=0
  linear_combination X*Y*cross - X^2*s - Y^2*r

/-- Two distinct unit neighbors on the radius-√3 circle are roots of the
same quadratic. Their root sum and product exclude equal sixth powers. -/
public theorem pure_fork {s : Finset Plane} {o x y z a b : Plane}
    (hx : x ∈ doubles s o) (hy : y ∈ doubles s o) (hz : z ∈ doubles s o)
    (px : Pure s o x) (py : Pure s o y) (pz : Pure s o z)
    (hxy : dist x y = 1) (hxz : dist x z = 1) (hyz : y ≠ z)
    (ha : a ∈ near y (near o s)) (hb : b ∈ near z (near o s)) :
    phase o a ≠ phase o b := by
  intro eq
  let X:=disp o x; let Y:=disp o y; let Z:=disp o z
  have witness : ∃ c, c ∈ near x (near o s) := by
    obtain ⟨c,hc,-⟩ := px
    exact ⟨c,hc⟩
  obtain ⟨c,hc⟩ := witness
  obtain ⟨rx,-⟩ := pure_data hx px hc
  obtain ⟨ry,sy⟩ := pure_data hy py ha
  obtain ⟨rz,sz⟩ := pure_data hz pz hb
  have qy : 3*(X^2+Y^2)-5*X*Y=0 := chord_three rx ry hxy
  have qz : 3*(X^2+Z^2)-5*X*Z=0 := chord_three rx rz hxz
  have diff : Y-Z≠0 := sub_ne_zero.mpr ((disp_inj o).ne hyz)
  have ss : 3*(Y+Z)-5*X=0 := by
    exact (mul_eq_zero.mp (show (Y-Z)*(3*(Y+Z)-5*X)=0 by
      linear_combination qy-qz)).resolve_left diff
  have pp : Y*Z=X^2 := by linear_combination (Y*ss-qy)/3
  have pol : 9*(Y^2+Z^2)-7*Y*Z=0 := by
    linear_combination (3*(Y+Z)+5*X)*ss-25*pp
  have same : Y^6=Z^6 := sy.trans ((congrArg (fun t : ℂ => -27*t) eq).trans sz.symm)
  have nz : Y*Z≠0 := mul_ne_zero (disp_ne (mem_outside.mp (mem_doubles.mp hy).1).1.1)
    (disp_ne (mem_outside.mp (mem_doubles.mp hz).1).1.1)
  apply nz
  rcases roots same with e | e | e | e
  · exact (diff (sub_eq_zero.mpr e)).elim
  · rw [e] at pol ⊢
    linear_combination -pol/25
  · linear_combination (9*e-pol)/16
  · linear_combination (pol-9*e)/2

end LeapsInBounds.Proofs.U13
