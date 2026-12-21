module

public import LeapsInBounds.Proofs.BookRamseyWeighted

@[expose] public section

/-! Elementary sums used below. Adapted from `BookRamseyGen.States`,
`BookRamseyGen.Filter` and `BookRamseyB3.Diamond` to avoid bringing in the
cell search machinery. See those modules for the general arguments. -/
namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 2500000

variable {V : Type} [Fintype V]
theorem even_double_sum [LinearOrder V] (f : V → V → ℤ) (sym : ∀ v w, f v w = f w v)
    (diag : ∀ v, f v v = 0) : ∃ z, ∑ v, ∑ w, f v w = 2 * z := by
  refine ⟨∑ v, ∑ w, if v < w then f v w else 0, ?_⟩
  have split (v w : V) : f v w = (if v < w then f v w else 0) + (if w < v then f w v else 0) := by
    rcases lt_trichotomy v w with h | rfl | h
    · simp [h, h.not_gt]
    · simp [diag]
    · simp [h, h.not_gt, sym v w]
  conv_lhs => rw [show (∑ v, ∑ w, f v w) = ∑ v, ∑ w, ((if v < w then f v w else 0) +
      (if w < v then f w v else 0)) from by simp only [← split]]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun v w => if w < v then f w v else 0)]
  ring

section Matrix
variable {N : ℕ} {b : ℤ} {A : Fin N → Fin N → ℤ}

/-- With `r = 2`, a red edge has no three distinct common red neighbours. -/
theorem pair_excl (h : Avoiding 2 b A) {u v x y z : Fin N} (huv : A u v = 1)
    (hx : A u x = 1 ∧ A v x = 1) (hy : A u y = 1 ∧ A v y = 1) (hz : A u z = 1 ∧ A v z = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have hc := h.red_cap u v huv
  rw [← card_redCommon h u v] at hc
  have hsub : ({x, y, z} : Finset (Fin N)) ⊆ redCommon A u v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_redCommon.mpr hx
    · exact mem_redCommon.mpr hy
    · exact mem_redCommon.mpr hz
  have h3 : ({x, y, z} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have := Finset.card_le_card hsub
  omega

/-- With `r = 2`, the degrees of a red `K_4` sum to at most `N + 8`: a vertex outside is red to at most one of
its four vertices. -/
theorem k4_deg (h : Avoiding 2 b A) {a c d e : Fin N} (hac : A a c = 1) (had : A a d = 1) (hae : A a e = 1)
    (hcd : A c d = 1) (hce : A c e = 1) (hde : A d e = 1) :
    deg A a + deg A c + deg A d + deg A e ≤ (N : ℤ) + 8 := by
  have hca := (h.symm c a).trans hac
  have hda := (h.symm d a).trans had
  have hea := (h.symm e a).trans hae
  have hdc := (h.symm d c).trans hcd
  have hec := (h.symm e c).trans hce
  have hed := (h.symm e d).trans hde
  have point (x : Fin N) : A a x + A c x + A d x + A e x ≤ 1 + 2 * ind {a, c, d, e} x := by
    have la := h.loopless a
    have lc := h.loopless c
    have ld := h.loopless d
    have le := h.loopless e
    have ba := h.binary a x
    have bc := h.binary c x
    have bd := h.binary d x
    have be := h.binary e x
    by_cases hx : x ∈ ({a, c, d, e} : Finset (Fin N))
    · have hi : ind {a, c, d, e} x = 1 := by simp only [ind, hx, ite_true]
      rw [hi]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    · have hi : ind {a, c, d, e} x = 0 := by simp only [ind, hx, ite_false]
      rw [hi]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      obtain ⟨xa, xc, xd, xe⟩ := hx
      have nac : ¬ (A a x = 1 ∧ A c x = 1) := fun hh =>
        pair_excl h hac ⟨had, hcd⟩ ⟨hae, hce⟩ hh (red_ne h hde) (Ne.symm xd) (Ne.symm xe)
      have nad : ¬ (A a x = 1 ∧ A d x = 1) := fun hh =>
        pair_excl h had ⟨hac, hdc⟩ ⟨hae, hde⟩ hh (red_ne h hce) (Ne.symm xc) (Ne.symm xe)
      have nae : ¬ (A a x = 1 ∧ A e x = 1) := fun hh =>
        pair_excl h hae ⟨hac, hec⟩ ⟨had, hed⟩ hh (red_ne h hcd) (Ne.symm xc) (Ne.symm xd)
      have ncd : ¬ (A c x = 1 ∧ A d x = 1) := fun hh =>
        pair_excl h hcd ⟨hca, hda⟩ ⟨hce, hde⟩ hh (red_ne h hae) (Ne.symm xa) (Ne.symm xe)
      have nce : ¬ (A c x = 1 ∧ A e x = 1) := fun hh =>
        pair_excl h hce ⟨hca, hea⟩ ⟨hcd, hed⟩ hh (red_ne h had) (Ne.symm xa) (Ne.symm xd)
      have nde : ¬ (A d x = 1 ∧ A e x = 1) := fun hh =>
        pair_excl h hde ⟨hda, hea⟩ ⟨hdc, hec⟩ hh (red_ne h hac) (Ne.symm xa) (Ne.symm xc)
      clear xa xc xd xe la lc ld le
      rcases ba with ba | ba <;> rcases bc with bc | bc <;> rcases bd with bd | bd <;>
        rcases be with be | be <;> omega
  have hsum : deg A a + deg A c + deg A d + deg A e = ∑ x, (A a x + A c x + A d x + A e x) := by
    simp only [deg, Finset.sum_add_distrib]
  have hle : (∑ x, (A a x + A c x + A d x + A e x)) ≤ ∑ x : Fin N, (1 + 2 * ind {a, c, d, e} x) :=
    Finset.sum_le_sum (fun x _ => point x)
  have hcard : (({a, c, d, e} : Finset (Fin N)).card : ℤ) ≤ 4 := by exact_mod_cast Finset.card_le_four
  have hr : (∑ x : Fin N, (1 + 2 * ind {a, c, d, e} x)) = (N : ℤ) + 2 * (({a, c, d, e} : Finset (Fin N)).card : ℤ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind]
    simp
  omega

end Matrix

namespace Edge
variable {N : ℕ} {b : ℤ} {A : Fin N → Fin N → ℤ}

theorem comm (h : Avoiding 2 b A) (i j : Fin N) : common A i j = common A j i := by
  rw [← card_redCommon h, ← card_redCommon h, redCommon, redCommon, Finset.inter_comm]

theorem cross (h : Avoiding 2 b A) (i j : Fin N) :
    common A i j = ∑ z, A i z * A j z := by
  unfold common
  exact Finset.sum_congr rfl fun z _ => by rw [h.symm z j]

def miss (A : Fin N → Fin N → ℤ) (i j k l z : Fin N) : ℤ :=
  if A i z = 0 ∧ A j z = 0 ∧ A k z = 0 ∧ A l z = 0 then 1 else 0

theorem refined (h : Avoiding 2 b A) {i j k l : Fin N}
    (e : A i j = 1) (p : A i k = 1) (q : A j k = 1)
    (r : A i l = 1) (t : A j l = 1) (ne : k ≠ l) (blue : A k l = 0) :
    deg A i + deg A j + (∑ z, miss A i j k l z) + deficit 2 b A k l ≤
      b + common A i j + common A i k + common A j k + common A i l + common A j l := by
  have point (z : Fin N) :
      (A i z + A j z - A i z * A j z) + (A k z + A l z - A k z * A l z) +
        (if z = i then 1 else 0) + (if z = j then 1 else 0) + miss A i j k l z ≤
      1 + A i z * A k z + A j z * A k z + A i z * A l z + A j z * A l z := by
    by_cases zi : z = i
    · subst z
      rw [h.symm j i,h.symm k i,h.symm l i]
      norm_num [miss,h.loopless,h.symm j i,e,p,r,red_ne h e]
    by_cases zj : z = j
    · subst z
      rw [h.symm k j,h.symm l j]
      norm_num [miss,h.loopless,e,q,t,zi]
    rcases h.binary i z with x | x <;> rcases h.binary j z with y | y <;>
      rcases h.binary k z with u | u <;> rcases h.binary l z with v | v <;>
      norm_num [miss,zi,zj,x,y,u,v]
  have tot := Finset.sum_le_sum (s := Finset.univ) fun z _ => point z
  have degree (x : Fin N) : (∑ z, A x z) = deg A x := rfl
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← cross h,degree] at tot
  have near := blue_pair_red_common 2 b k l ne blue
  omega

theorem miss_nn (A : Fin N → Fin N → ℤ) (i j k l z : Fin N) :
    0 ≤ miss A i j k l z := by unfold miss; split <;> decide

theorem diamond (h : Avoiding 2 b A) {i j k l : Fin N}
    (e : A i j = 1) (p : A i k = 1) (q : A j k = 1)
    (r : A i l = 1) (t : A j l = 1) (ne : k ≠ l) (blue : A k l = 0) :
    deg A i + deg A j + (∑ z, miss A i j k l z) ≤
      b + common A i j + common A i k + common A j k + common A i l + common A j l := by
  have := refined h e p q r t ne blue
  have := deficit_nonnegative h k l
  omega

theorem side (h : Avoiding 2 b A) {i j k : Fin N}
    (a : A i j = 1) (e : A j k = 1) (c : A k i = 1)
    (no : ∀ l, A i l = 1 → A j l = 1 → A k l = 1 → False) :
    common A i j = 1 ∨ (common A i j = 2 ∧
      deg A i + deg A j ≤ b + 4 + (common A i j + common A j k + common A k i)) := by
  have d := (h.symm i k).trans c
  have mem : k ∈ redCommon A i j := mem_redCommon.mpr ⟨d,e⟩
  have hm := Finset.card_pos.mpr (show (redCommon A i j).Nonempty from ⟨k,mem⟩)
  have hu := h.red_cap i j a
  have hn := card_redCommon h i j
  by_cases he : common A i j = 1
  · exact Or.inl he
  obtain ⟨l,hl,ne⟩ := Finset.exists_mem_ne (show 1 < (redCommon A i j).card by omega) k
  obtain ⟨p,q⟩ := mem_redCommon.mp hl
  have hd := diamond h a d e p q ne.symm ((h.binary k l).resolve_right (no l p q))
  have nn := Finset.sum_nonneg (s := Finset.univ) fun z _ => miss_nn A i j k l z
  have u := h.red_cap i l p
  have v := h.red_cap j l q
  rw [comm h i k] at hd
  exact Or.inr ⟨by omega,by omega⟩

end Edge
end LeapsInBounds.Proofs.B315
