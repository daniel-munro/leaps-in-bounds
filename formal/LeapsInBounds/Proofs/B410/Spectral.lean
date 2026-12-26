module
public import Mathlib.Analysis.Matrix.Spectrum
public import LeapsInBounds.Proofs.B410.Pairs

@[expose] public section

namespace LeapsInBounds.Proofs.B410

namespace Gram
open Finset
noncomputable section

def sgn (x : ℝ) : ℝ := if 0 < x then 1 else -1

-- Upper bounds for sign on [-√10,-2] ∪ [2,√10]. Both errors factor over ℚ.
theorem upperSign0 (x e : ℝ) (he : e = 7 - x*x) (hl : -3 ≤ e) (hu : e ≤ 3) :
    2549872833241459831110253385423 * sgn x ≤
    7185569941817571127868266923 + 6121258883396295909920250000*e +
    966217077636801423647499684250*x + 72790325825287599055437500000*(x*e) +
    3078519399083325625000000000*(e*e) + 7080038990687500000000000000*(x*(e*e)) := by
  unfold sgn
  split
  next hx =>
    have h2 : 2 ≤ x := by nlinarith
    have H : 0 ≤ 250*(x-2)*(500*x-1447)^2*(113280623851000000000*x^2+931485808936921210000*x+2243749072203610962593) := by positivity
    subst e; linarith only [H]
  next hx =>
    let y := -x
    have hy : 0 ≤ y := by unfold y; linarith
    have h2 : 0 ≤ 31623 - 10000*y := by
      unfold y; nlinarith [sq_nonneg (x + 31623/10000)]
    have H : 0 ≤ 2*(500*y-1291)^2*(31623-10000*y)*(1416007798137500000*y^2+11174401849815601125*y+26095541311407376571) := by positivity
    unfold y at H
    subst e; linarith only [H]

theorem upperSign1 (x e : ℝ) (he : e = 7 - x*x) (hl : -3 ≤ e) (hu : e ≤ 3) :
    157661339972454333450983667992873 * sgn x ≤
    162400914953503527514716992873 + 325200142646547393699461500000*e +
    59651220335666810953447283250000*x + 4401129634307981104496000000000*(x*e) +
    306995001655854356500000000000*(e*e) + 447286952082055000000000000000*(x*(e*e)) := by
  unfold sgn
  split
  next hx =>
    have h2 : 2 ≤ x := by nlinarith
    have H : 0 ≤ 250000*(x-2)*(1000*x-2797)^2*(1789147808328220000*x^2+14814768463067920106*x+35836900938691049849) := by positivity
    subst e; linarith only [H]
  next hx =>
    let y := -x
    have hy : 0 ≤ y := by unfold y; linarith
    have h2 : 0 ≤ 31623 - 10000*y := by
      unfold y; nlinarith [sq_nonneg (x + 31623/10000)]
    have H : 0 ≤ 2*(500*y-1317)^2*(31623-10000*y)*(89457390416411000000*y^2+692753638096298782000*y+1596569819067610855159) := by positivity
    unfold y at H
    subst e; linarith only [H]

structure TraceBounds (a b e2 de2 : ℝ) : Prop where
  size : a + b = 28
  pos : 0 ≤ a
  caseA : a ≤ 13 ∨ a = 16
  top : e2 ≤ 84+2*b
  lo : -6 ≤ de2
  hi : de2 ≤ 190-7*a
  tight : a = 16 → e2 ≤ 84 ∧ de2 ≤ 54

theorem sign_contra (x e : V → ℝ) (a b : ℝ)
    (he : ∀ i, e i = 7 - x i*x i) (hl : ∀ i, -3 ≤ e i) (hu : ∀ i, e i ≤ 3)
    (tr : ∑ i, x i = 18) (trE : ∑ i, e i = 0)
    (trDE : ∑ i, x i * e i = 2*a-2)
    (h : TraceBounds a b (∑ i, e i * e i) (∑ i, x i * (e i * e i))) : False := by
  have lower : 6 < ∑ i, sgn (x i) := by
    have hs := sum_le_sum (s := univ) (fun i _ =>
      upperSign0 (-x i) (e i) (by rw [he]; ring) (hl i) (hu i))
    have inv (i) : sgn (-x i) = -sgn (x i) := by
      have := hu i
      rw [he] at this
      unfold sgn
      split_ifs <;> nlinarith
    simp only [inv, mul_neg, neg_mul, sum_neg_distrib, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum, tr, trE, trDE] at hs
    linarith only [hs,h.top,h.lo,h.pos,h.size]
  have upper : (∑ i, sgn (x i)) < 8 := by
    rcases h.caseA with small | eq
    · have hs := sum_le_sum (s := univ) (fun i _ => upperSign0 (x i) (e i) (he i) (hl i) (hu i))
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        ← mul_sum, tr, trE, trDE] at hs
      linarith only [hs,h.top,h.hi,h.size,small]
    · have hs := sum_le_sum (s := univ) (fun i _ => upperSign1 (x i) (e i) (he i) (hl i) (hu i))
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        ← mul_sum, tr, trE, trDE] at hs
      linarith only [hs,(h.tight eq).1,(h.tight eq).2,eq]
  let n := (univ.filter fun i => 0 < x i).card
  have eq : ∑ i, sgn (x i) = (n : ℝ)*2 - 28 := by
    have hh (i) : sgn (x i) = (if 0 < x i then (2 : ℝ) else 0) - 1 := by
      unfold sgn; split <;> norm_num
    simp only [hh, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, card_univ,
      Fintype.card_fin]
    simp [n,V]
  by_cases hn : n ≤ 17
  · have hh : (n : ℝ) ≤ 17 := by exact_mod_cast hn
    linarith
  have hh : 18 ≤ (n : ℝ) := by exact_mod_cast (show 18 ≤ n by omega)
  linarith

end

end Gram

namespace Gram
open Finset Matrix
noncomputable section

abbrev Mat := Matrix V V ℝ

theorem spectral_contra (D F : Mat) (a b : ℝ)
    (hd : D.IsHermitian) (hf : F = (7 : ℝ) • (1 : Mat) - D * D)
    (pos : ∀ i j, 0 ≤ F i j) (reg : ∀ i, ∑ j, F i j = 3)
    (tr : D.trace = 18) (trE : F.trace = 0) (trDE : (D * F).trace = 2*a-2)
    (hb : TraceBounds a b (F * F).trace (D * (F * F)).trace) : False := by
  let x := hd.eigenvalues
  let e (i) := 7 - x i * x i
  have bound (i) : |e i| ≤ 3 := by
    let v := (hd.eigenvectorBasis i).ofLp
    have ne : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hd.eigenvectorBasis.orthonormal.ne_zero i)
    have dv : D *ᵥ v = x i • v := hd.mulVec_eigenvectorBasis i
    have eq : F *ᵥ v = e i • v := by
      rw [hf, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dv,
        mulVec_smul, dv, smul_smul, ← sub_smul]
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => |v j|) univ_nonempty
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    have hp : 0 < |v j| := (abs_pos.mpr hk).trans_le (hj k (mem_univ _))
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_mul, show e i * v j = (e i • v) j from rfl, ← eq, mulVec, dotProduct, ← reg j, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_of_nonneg (pos j l)]
    exact mul_le_mul_of_nonneg_left (hj l (mem_univ _)) (pos j l)
  let c := Unitary.conjStarAlgAut ℝ Mat (star hd.eigenvectorUnitary)
  have keep (T : Mat) : (c T).trace = T.trace := by
    rw [show c T = _ from Unitary.conjStarAlgAut_star_apply hd.eigenvectorUnitary T,
      trace_mul_cycle, hd.eigenvectorUnitary.property.2, one_mul]
  have dx : c D = diagonal x := hd.conjStarAlgAut_star_eigenvectorUnitary
  have fe : c F = diagonal e := by
    rw [hf, map_sub, map_smul, map_one, map_mul, dx, diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [h, e]
  rw [← keep D, dx, trace_diagonal] at tr
  rw [← keep F, fe, trace_diagonal] at trE
  rw [← keep (D*F), map_mul, dx, fe, diagonal_mul_diagonal, trace_diagonal] at trDE
  rw [← keep (F*F), ← keep (D*(F*F))] at hb
  simp only [map_mul, dx, fe, diagonal_mul_diagonal, trace_diagonal] at hb
  exact sign_contra x e a b (fun _ => rfl) (fun i => (abs_le.mp (bound i)).1)
    (fun i => (abs_le.mp (bound i)).2) tr trE trDE hb

def mass (A : M) (u i : V) := ∑ j, E A i j * A u j
def normE (A : M) := ∑ i, ∑ j, E A i j * E A i j
def walkE (A : M) := ∑ i, ∑ u, E A i u * mass A u i
def redE (A : M) (i : V) := ∑ j, E A i j * A i j

theorem trace_contra {A : M} (h : Avoid A) (hr : ∀ i, deg A i = 11)
    (a b : ℤ) (he : ∑ i, redE A i = 28+2*a)
    (hb : TraceBounds a b (normE A) ((normE A : ℝ) + walkE A - 90)) : False := by
  let X : Mat := Matrix.of fun i j => (A i j : ℝ)
  let J : Mat := Matrix.of fun _ _ => (1 : ℝ)
  let F : Mat := Matrix.of fun i j => (E A i j : ℝ)
  let D := X + 1 - (5/14 : ℝ) • J
  have xs (i j) : X i j = X j i := congrArg Int.cast (h.symm i j)
  have fs (i j) : F i j = F j i := congrArg Int.cast (symmetric h hr i j)
  have xr (i) : ∑ j, X i j = 11 := by
    simp only [X, of_apply, ← Int.cast_sum]; exact_mod_cast hr i
  have fr (i) : ∑ j, F i j = 3 := by
    simp only [F, of_apply, ← Int.cast_sum]; exact_mod_cast row hr i
  have rowJ (Y : Mat) (s : ℝ) (ys : ∀ i j, Y i j = Y j i) (yr : ∀ i, ∑ j, Y i j = s) :
      Y * J = s • J ∧ J * Y = s • J := by
    constructor <;> ext i j <;> simp only [Matrix.mul_apply, J, of_apply, Matrix.smul_apply, smul_eq_mul,
      mul_one, one_mul]
    · exact yr _
    rw [sum_congr rfl fun k _ => ys k j, yr]
  obtain ⟨xj,jx⟩ := rowJ X 11 xs xr
  obtain ⟨_,jf⟩ := rowJ F 3 fs fr
  have jj : J * J = (28 : ℝ) • J := (rowJ J 28 (by intros; rfl) (by simp [J,V])).1
  have jt : J.trace = 28 := by simp [trace,J,V]
  have ft : F.trace = 0 := by
    simp [F, trace, E, deficit_diag h]
  have xt : X.trace = 0 := by simp [X, trace, h.loopless]
  have sq : F = (7 : ℝ) • (1 : Mat) - D * D := by
    simp only [D, sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      mul_one, xj, jx, jj]
    ext i j
    have xx : (X * X) i j = (common A i j : ℝ) := by
      simp [Matrix.mul_apply, X, common]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, xx, X, F, J, of_apply, formula hr,
      Matrix.one_apply]
    split <;> push_cast <;> ring
  have ef : (X * F).trace = 28+2*(a : ℝ) := by
    rw [show (28:ℝ)+2*a = ((∑ i, redE A i : ℤ) : ℝ) by simp [he]]
    simp only [trace, diag_apply, Matrix.mul_apply, redE, Int.cast_sum, Int.cast_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [fs j i, mul_comm]; rfl
  have ff : (F * F).trace = (normE A : ℝ) := by
    simp only [trace, diag_apply, Matrix.mul_apply, normE, Int.cast_sum, Int.cast_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [fs j i]; rfl
  have xf : (X * (F * F)).trace = (walkE A : ℝ) := by
    rw [trace_mul_cycle']
    simp only [trace, diag_apply, Matrix.mul_apply, walkE, mass, Int.cast_sum, Int.cast_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
    apply congrArg ((F i u) * ·)
    exact sum_congr rfl fun j _ => by rw [fs j i, mul_comm]; rfl
  refine spectral_contra D F a b ?_ sq (fun i j => by
    change 0 ≤ (E A i j : ℝ); exact_mod_cast (show 0 ≤ E A i j from deficit_nonnegative h _ _))
    fr ?_ ft ?_ ?_
  · apply IsHermitian.ext
    intro i j
    simp only [star_trivial, D, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, xs j i, Matrix.one_apply,
      eq_comm (a := j)]
    rfl
  · simp [D, trace_sub, trace_add, trace_smul, jt, xt, V]; norm_num
  · rw [show D = X + 1 - (5/14 : ℝ) • J from rfl, sub_mul, add_mul, one_mul, Matrix.smul_mul, jf,
      trace_sub, trace_add, trace_smul, trace_smul, ft, jt, ef]
    simp; ring
  · change TraceBounds _ _ _ (((X + 1 - (5/14 : ℝ) • J) * (F * F)).trace)
    rw [sub_mul, add_mul, one_mul, Matrix.smul_mul, ← Matrix.mul_assoc J, jf,
      Matrix.smul_mul, jf, trace_sub, trace_add, trace_smul, trace_smul, trace_smul, ff, xf, jt,
      add_comm (walkE A : ℝ)]
    norm_num
    exact hb

end
