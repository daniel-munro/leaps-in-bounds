module

public import LeapsInBounds.Proofs.BookRamseyRow4.Local

@[expose] public section

/-!
# Rooted cut for page cap five

Adapted from the BookRamseyRow4 files in Leaps in Bounds.
Copyright (c) 2025 Daniel Munro, distributed under the MIT License.
-/

namespace LeapsInBounds.Proofs.BookRamsey614.CutTheory

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

open LeapsInBounds.Proofs.BookRamseyRow4
variable {N : ℕ} {A : Fin N → Fin N → ℤ}

def W (n N k t a d : ℤ) : ℤ :=
  k * (a * (5 - a) + (2 * d - (N - n)) * (k - 1 - a) - 2 * t * (d - 1 - a)) +
    (N - 1 - k) * t * (t + 1)

/-- The term of a neighbour `x` of the root in the cut identity (`Fcut` with `a = 1`). -/
def P (n N k d q : ℤ) : ℤ := Fcut 5 (N - 1 - n) k d 1 q

/-- `W` in terms of `P`. -/
theorem W_eq (n N k t q d : ℤ) :
    W n N k t q d = k * (P n N k d q - 2 * t * (d - 1 - q) - ((N - 1 - n) + 1) * (k - 1)) +
      (N - 1 - k) * t * (t + 1) := by
  unfold W P Fcut
  ring

/-- The cut identity at `o` with the outside terms bounded (`τ = t`). -/
theorem cut_bound (n : ℤ) (h : Avoiding 5 (n - 1) A) (o : Fin N) (t : ℤ) :
    (∑ x, ∑ y, A o x * A o y * deficit 5 (n - 1) A x y) ≤ -(((N : ℤ) - 1 - n) + 1) * (deg A o * (deg A o - 1)) +
      ∑ v, (if v = o then 0 else
        A o v * P n N (deg A o) (deg A v) (cX A o v) +
          (1 - A o v) * (t * (t + 1) - 2 * t * cX A o v)) := by
  have hD : ∀ x y, deficit 5 (n - 1) A x y =
      A x y * (5 + ((N : ℤ) - 1 - n) - dX A x - dX A y) + (dX A x + dX A y - ((N : ℤ) - 1 - n)) - cX A x y +
        (if x = y then ((N : ℤ) - 1 - n) - dX A x else 0) := by
    intro x y
    unfold deficit
    rw [common_eq_cX h]
    simp only [deg_eq_dX]
    split_ifs <;> ring
  have id := cut_ident A h.symm (A_sq h) h.loopless 5 ((N : ℤ) - 1 - n) (deficit 5 (n - 1) A) hD o
  simp only [← deg_eq_dX] at id
  have term : ∀ v, (if v = o then 0 else Fcut 5 ((N : ℤ) - 1 - n) (deg A o) (deg A v) (A o v) (cX A o v)) ≤
      (if v = o then 0 else
        A o v * P n N (deg A o) (deg A v) (cX A o v) + (1 - A o v) * (t * (t + 1) - 2 * t * cX A o v)) := by
    intro v
    split_ifs with hv
    · exact le_refl _
    · rcases h.binary o v with e | e
      · rw [e]
        simp only [Fcut]
        nlinarith [quad_ge (cX A o v) t]
      · rw [e]
        simp only [P]
        exact le_of_eq (by ring)
  have := sum_le_sum (fun v (_ : v ∈ univ) => term v)
  linarith

/-- The rooted row. -/
theorem retained (n : ℤ) (h : Avoiding 5 (n - 1) A) (o : Fin N) (t : ℤ) :
    deg A o * (∑ x, ∑ y, A o x * A o y * deficit 5 (n - 1) A x y) ≤
      ∑ x, A o x * W n N (deg A o) t (common A o x) (deg A x) := by
  have cb := cut_bound n h o t
  set k := deg A o with hk
  have hdeg : ∑ x, A o x = k := rfl
  have hco : cX A o o = k := by
    simp only [cX, hk, deg]
    exact sum_congr rfl (fun w _ => A_sq h o w)
  have hsc : ∑ v, cX A o v = ∑ x, A o x * deg A x := by
    simp only [cX, deg]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [← mul_sum]
    congr 1
    apply sum_congr rfl
    intro v _
    rw [h.symm v w]
  have hite : ∀ g : Fin N → ℤ, ∑ v, (if v = o then 0 else g v) = ∑ v, g v - g o := by
    intro g
    have : ∀ v, (if v = o then 0 else g v) = g v - (if v = o then g o else 0) := by
      intro v; by_cases e : v = o
      · subst e; simp
      · simp [e]
    rw [sum_congr rfl (fun v _ => this v), sum_sub_distrib]
    simp
  rw [hite (fun v => A o v * P n N k (deg A v) (cX A o v) + (1 - A o v) * (t * (t + 1) - 2 * t * cX A o v))] at cb
  have hoo : A o o = 0 := h.loopless o
  simp only [hoo, hco, zero_mul, sub_zero, one_mul, zero_add] at cb
  -- expand the sums of the cut bound
  have e1 : ∑ v, (A o v * P n N k (deg A v) (cX A o v) + (1 - A o v) * (t * (t + 1) - 2 * t * cX A o v)) =
      ∑ v, A o v * P n N k (deg A v) (cX A o v) + t * (t + 1) * ((N : ℤ) - k) -
        2 * t * (∑ x, A o x * deg A x - ∑ v, A o v * cX A o v) := by
    have sp : ∀ v, A o v * P n N k (deg A v) (cX A o v) + (1 - A o v) * (t * (t + 1) - 2 * t * cX A o v) =
        A o v * P n N k (deg A v) (cX A o v) + t * (t + 1) - t * (t + 1) * A o v -
          2 * t * cX A o v + 2 * t * (A o v * cX A o v) := by
      intro v; ring
    rw [sum_congr rfl (fun v _ => sp v)]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsc, hdeg, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [e1] at cb
  -- the rooted row in the same terms
  have e2 : ∑ x, A o x * W n N k t (common A o x) (deg A x) =
      k * (∑ x, A o x * P n N k (deg A x) (cX A o x) -
        2 * t * (∑ x, A o x * deg A x - k - ∑ x, A o x * cX A o x) - (((N : ℤ) - 1 - n) + 1) * (k - 1) * k) +
        ((N : ℤ) - 1 - k) * t * (t + 1) * k := by
    have sp : ∀ x, A o x * W n N k t (common A o x) (deg A x) =
        k * (A o x * P n N k (deg A x) (cX A o x) - 2 * t * (A o x * deg A x - A o x - A o x * cX A o x) -
          (((N : ℤ) - 1 - n) + 1) * (k - 1) * A o x) + ((N : ℤ) - 1 - k) * t * (t + 1) * A o x := by
      intro x; rw [W_eq, common_eq_cX h]; ring
    rw [sum_congr rfl (fun x _ => sp x)]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hdeg]
  rw [e2]
  have k0 : 0 ≤ k := deg_nonneg h o
  have inner : (∑ x, ∑ y, A o x * A o y * deficit 5 (n - 1) A x y) ≤
      ∑ x, A o x * P n N k (deg A x) (cX A o x) -
      2 * t * (∑ x, A o x * deg A x - k - ∑ x, A o x * cX A o x) - (((N : ℤ) - 1 - n) + 1) * (k - 1) * k +
      ((N : ℤ) - 1 - k) * t * (t + 1) := by
    nlinarith [cb]
  nlinarith [mul_le_mul_of_nonneg_left inner k0]

theorem rooted_row (n : ℤ) (h : Avoiding 5 (n - 1) A) (o : Fin N) (t : ℤ) :
    0 ≤ ∑ x, A o x * W n N (deg A o) t (common A o x) (deg A x) := by
  refine le_trans ?_ (retained n h o t)
  exact mul_nonneg (deg_nonneg h o) (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (A_nonneg h o x) (A_nonneg h o y)) (deficit_nonnegative h x y))

theorem cap_blue (n : ℤ) (h : Avoiding 5 (n - 1) A) {x y : Fin N} (hne : x ≠ y) (hxy : A x y = 0) :
    common A x y ≤ deg A x + deg A y - ((N : ℤ) - 1 - n) := by
  have := deficit_nonnegative h x y
  unfold deficit at this
  rw [hxy] at this
  simp only [hne, ite_false] at this
  linarith

/-- With page cap 5, a red `K_4` has degree sum at most `N + 26`. -/
theorem k4_sum (h : Avoiding 5 b A) {a c d e : Fin N} (hac : A a c = 1) (had : A a d = 1) (hae : A a e = 1)
    (hcd : A c d = 1) (hce : A c e = 1) (hde : A d e = 1) :
    deg A a + deg A c + deg A d + deg A e ≤ (N : ℤ) + 26 := by
  have ne : ∀ {u v : Fin N}, A u v = 1 → u ≠ v := fun huv e => by rw [e, h.loopless] at huv; norm_num at huv
  have g0 : ∀ w, 0 ≤ k4g A a c d e w := by
    intro w
    simp only [k4g]
    rcases h.binary a w with e1 | e1 <;> rcases h.binary c w with e2 | e2 <;>
      rcases h.binary d w with e3 | e3 <;> rcases h.binary e w with e4 | e4 <;>
      rw [e1, e2, e3, e4] <;> norm_num
  have hca : A c a = 1 := by rw [h.symm]; exact hac
  have hda : A d a = 1 := by rw [h.symm]; exact had
  have hea : A e a = 1 := by rw [h.symm]; exact hae
  have hdc : A d c = 1 := by rw [h.symm]; exact hcd
  have hec : A e c = 1 := by rw [h.symm]; exact hce
  have hed : A e d = 1 := by rw [h.symm]; exact hde
  have ga : k4g A a c d e a = 1 := by simp only [k4g, h.loopless, hca, hda, hea]; norm_num
  have gc : k4g A a c d e c = 1 := by simp only [k4g, h.loopless, hac, hdc, hec]; norm_num
  have gd : k4g A a c d e d = 1 := by simp only [k4g, h.loopless, had, hcd, hed]; norm_num
  have ge : k4g A a c d e e = 1 := by simp only [k4g, h.loopless, hae, hce, hde]; norm_num
  have ac := ne hac; have ad := ne had; have ae := ne hae; have cd := ne hcd; have ce := ne hce; have de := ne hde
  have four : (4 : ℤ) ≤ ∑ w, k4g A a c d e w := by
    have sub : ({a, c, d, e} : Finset (Fin N)) ⊆ univ := subset_univ _
    have := sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => g0 w)
    rw [sum_insert (by simp [ac, ad, ae]), sum_insert (by simp [cd, ce]), sum_insert (by simp [de]),
      sum_singleton, ga, gc, gd, ge] at this
    linarith
  have expand : ∑ w, k4g A a c d e w = (N : ℤ) + (cX A a c + cX A a d + cX A a e + cX A c d + cX A c e + cX A d e) -
      (deg A a + deg A c + deg A d + deg A e) := by
    simp only [k4g, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, cX, deg]
  have c1 := h.red_cap a c hac; have c2 := h.red_cap a d had; have c3 := h.red_cap a e hae
  have c4 := h.red_cap c d hcd; have c5 := h.red_cap c e hce; have c6 := h.red_cap d e hde
  rw [common_eq_cX h] at c1 c2 c3 c4 c5 c6
  linarith

/-- The two-page bound: a red edge `ox` with two pages `y, z`, blue to each other. -/
theorem two_page_bound (n : ℤ) (h : Avoiding 5 (n - 1) A) {o x y z : Fin N} (hox : A o x = 1) (hoy : A o y = 1)
    (hoz : A o z = 1) (hxy : A x y = 1) (hxz : A x z = 1) (hyz : A y z = 0) (hne : y ≠ z) :
    deg A o + deg A x ≤ n + 9 + common A o x + common A o y + common A o z := by
  have tp := two_page A h.symm h.binary h.loopless hox hoy hxy hoz hxz
  rw [hyz] at tp
  have bl := cap_blue n h hne hyz
  have r1 := h.red_cap x y hxy
  have r2 := h.red_cap x z hxz
  rw [common_eq_cX h] at bl r1 r2
  rw [common_eq_cX h, common_eq_cX h, common_eq_cX h]
  have s1 : cX A y o = cX A o y := cX_comm A y o
  have s2 : cX A z o = cX A o z := cX_comm A z o
  have s3 : cX A y x = cX A x y := cX_comm A y x
  have s4 : cX A z x = cX A x z := cX_comm A z x
  simp only [Fintype.card_fin] at tp
  simp only [deg] at bl ⊢
  simp only [dX] at tp
  linarith

end LeapsInBounds.Proofs.BookRamsey614.CutTheory
