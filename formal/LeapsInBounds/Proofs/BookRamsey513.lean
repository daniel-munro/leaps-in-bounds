module

public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# `R(B₅, B₁₃) ≤ 37`

A counting proof that every red-blue coloring of `K₃₇` contains a red `B₅` or a blue `B₁₃`.
Suppose not, and let `d_x` be the red degree of `x`.

* A red edge has at most 4 common red neighbors, and a red non-edge `xy` has at most
  `d_x + d_y - 23` (otherwise its blue common neighbors give a blue `B₁₃`).
  The slacks in these two caps, summed over ordered pairs, equal
  `T = Σ_x (-3 d_x² + 100 d_x - 828) ≥ 0`.
* Lemma 1: a red `K₄` has degree sum at most 57.
* Lemma 2: call a red edge `uv` heavy if `d_u + d_v ≥ 32`. If a heavy edge has at least
  two common red neighbors and its whole common neighborhood is independent, the caps force
  four common neighbors whose six-element private-neighbor sets must be pairwise disjoint
  within a set of size 22, a contradiction. So a heavy edge with at least two common
  neighbors lies in a red `K₄`.
* Lemma 3: by Lemma 1, one of those common neighbors has degree at most 12, and each such
  vertex has at most 24 red edges in its neighborhood. So at most `24 q` heavy edges have
  slack less than 3, where `q` counts vertices of degree at most 12, and
  `3 M ≤ T + 144 q` for the number `M` of heavy ordered pairs.
* Section 5: linear inequalities on the degree histogram leave only twenty vertices of
  degree 15 and seventeen of degree 16. Then the slack at a vertex of degree 15 allows at
  most seven neighbors of degree 16, so at least 132 ordered red pairs join two vertices
  of degree 16, all heavy, while `T = 8 < 3 · 132`.

The counting framework follows tre1d's book Ramsey proofs (pull requests 213, 220 and 223).
The tight-case argument of Lemma 2 parallels `common_red_clique` in pull request 213, including
the four pairwise disjoint six-element private-neighbor sets. The deficit and weighted triangle
framework, including low-degree charging, has precedents in pull requests 220 and 223. The
adjacency and deficit setup traces back to HITESH4577's `R(B₅, B₉)` formalization (pull request
129, <https://doi.org/10.5281/zenodo.24559340>).

The proof was found by ChatGPT (GPT-6.2) and formalized by Claude Opus 5.5 and Claude Fable 5.2
in Claude Code, directed by Ruslan Varfolomeev (iFrav).
-/

namespace LeapsInBounds.Proofs.BookRamsey513

open Finset

abbrev V := Fin 37

section Defs

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Red adjacency as an integer indicator. -/
def A (x y : V) : ℤ := if G.Adj x y then 1 else 0

/-- Red degree. -/
def dg (x : V) : ℤ := ∑ y, A G x y

/-- Red codegree: the number of common red neighbors. -/
def cd (x y : V) : ℤ := ∑ z, A G x z * A G y z

/-- The two page caps of a coloring of `K₃₇` without a red `B₅` or a blue `B₁₃`. -/
structure Good : Prop where
  red : ∀ x y, G.Adj x y → cd G x y ≤ 4
  blue : ∀ x y, x ≠ y → ¬ G.Adj x y → cd G x y + 23 ≤ dg G x + dg G y

end Defs

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem A_symm (x y : V) : A G x y = A G y x := by
  unfold A
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have h' : ¬ G.Adj y x := fun h' => h h'.symm
    simp [h, h']

theorem A_self (x : V) : A G x x = 0 := by simp [A]

theorem A_of_adj {x y : V} (h : G.Adj x y) : A G x y = 1 := by simp [A, h]

theorem A_of_not {x y : V} (h : ¬ G.Adj x y) : A G x y = 0 := by simp [A, h]

theorem A_nonneg (x y : V) : 0 ≤ A G x y := by unfold A; split_ifs <;> norm_num

theorem A_le_one (x y : V) : A G x y ≤ 1 := by unfold A; split_ifs <;> norm_num

theorem A_sq (x y : V) : A G x y * A G x y = A G x y := by unfold A; split_ifs <;> norm_num

theorem dg_eq_col (z : V) : ∑ y, A G y z = dg G z := by
  unfold dg
  exact Finset.sum_congr rfl (fun y _ => A_symm y z)

theorem cd_self (x : V) : cd G x x = dg G x := by
  unfold cd dg
  exact Finset.sum_congr rfl (fun z _ => A_sq x z)

theorem cd_symm (x y : V) : cd G x y = cd G y x := by
  unfold cd
  exact Finset.sum_congr rfl (fun z _ => mul_comm _ _)

theorem cd_nonneg (x y : V) : 0 ≤ cd G x y :=
  Finset.sum_nonneg (fun z _ => mul_nonneg (A_nonneg x z) (A_nonneg y z))

theorem dg_nonneg (x : V) : 0 ≤ dg G x := Finset.sum_nonneg (fun y _ => A_nonneg x y)

theorem dg_le (x : V) : dg G x ≤ 36 := by
  have h : ∀ y, A G x y ≤ 1 - (if y = x then 1 else 0) := by
    intro y
    split_ifs with h
    · subst h; simp [A_self]
    · simpa using A_le_one x y
  have := Finset.sum_le_sum (s := univ) (fun y _ => h y)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
  unfold dg
  simpa using this

/-! ## From graphs to page caps -/

theorem cd_eq_card (x y : V) :
    cd G x y = ((univ.filter fun z => G.Adj x z ∧ G.Adj y z).card : ℤ) := by
  rw [Finset.natCast_card_filter]
  unfold cd A
  refine Finset.sum_congr rfl (fun z _ => ?_)
  by_cases h1 : G.Adj x z <;> by_cases h2 : G.Adj y z <;> simp [h1, h2]

theorem hasBook_of (H : SimpleGraph V) [DecidableRel H.Adj] (m : ℕ) (x y : V) (h : H.Adj x y)
    (hm : m ≤ (univ.filter fun z => H.Adj x z ∧ H.Adj y z).card) :
    BookRamsey.HasBook H m := by
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hm
  exact ⟨x, y, h, s, hcard, fun w hw => (Finset.mem_filter.mp (hs hw)).2⟩

theorem good_of (hr : ¬ BookRamsey.HasBook G 5) (hb : ¬ BookRamsey.HasBook Gᶜ 13) :
    Good G := by
  classical
  constructor
  · intro x y h
    by_contra hc
    rw [cd_eq_card] at hc
    exact hr (hasBook_of G 5 x y h (by omega))
  · intro x y hne hxy
    by_contra hc
    have hyx : ¬ G.Adj y x := fun h => hxy h.symm
    have key : ∀ z, (if Gᶜ.Adj x z ∧ Gᶜ.Adj y z then (1 : ℤ) else 0) =
        1 - A G x z - A G y z + A G x z * A G y z -
          (if z = x then 1 else 0) - (if z = y then 1 else 0) := by
      intro z
      by_cases hzx : z = x
      · subst hzx
        simp [A, hyx, hne]
      by_cases hzy : z = y
      · subst hzy
        simp [A, hxy, Ne.symm hne]
      have h1 : x ≠ z := Ne.symm hzx
      have h2 : y ≠ z := Ne.symm hzy
      by_cases a1 : G.Adj x z <;> by_cases a2 : G.Adj y z <;>
        simp [A, a1, a2, h1, h2, hzx, hzy, SimpleGraph.compl_adj]
    have hsum : ((univ.filter fun z => Gᶜ.Adj x z ∧ Gᶜ.Adj y z).card : ℤ) =
        35 - dg G x - dg G y + cd G x y := by
      rw [Finset.natCast_card_filter, Finset.sum_congr rfl (fun z _ => key z)]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      unfold dg cd
      norm_num
      ring
    exact hb (hasBook_of Gᶜ 13 x y ⟨hne, hxy⟩ (by omega))

/-! ## The pair slacks and the degree budget -/

section Slack

variable (G) in
/-- The slack of an ordered pair of distinct vertices in its page cap. -/
def sl (x y : V) : ℤ :=
  if x = y then 0 else if G.Adj x y then 4 - cd G x y else dg G x + dg G y - 23 - cd G x y

variable (G) in
/-- The total slack of the pairs at a vertex. -/
def row (x : V) : ℤ := ∑ y, sl G x y

/-- The degree budget `b(d) = -3d² + 100d - 828`. -/
def bud (d : ℤ) : ℤ := -3 * d ^ 2 + 100 * d - 828

theorem sl_nonneg (hG : Good G) (x y : V) : 0 ≤ sl G x y := by
  unfold sl
  split_ifs with h1 h2
  · exact le_refl 0
  · have := hG.red x y h2; omega
  · have := hG.blue x y h1 h2; omega

theorem row_nonneg (hG : Good G) (x : V) : 0 ≤ row G x :=
  Finset.sum_nonneg (fun y _ => sl_nonneg hG x y)

theorem sl_pt (x y : V) : sl G x y = dg G x + dg G y - 23 - cd G x y +
    A G x y * (27 - dg G x - dg G y) - (if y = x then dg G x - 23 else 0) := by
  by_cases h : y = x
  · subst h
    simp [sl, A_self, cd_self]
    ring
  · have h' : x ≠ y := Ne.symm h
    unfold sl A
    by_cases ha : G.Adj x y
    · simp [h, h', ha]; ring
    · simp [h, h', ha]

theorem cd_row (x : V) : ∑ y, cd G x y = ∑ z, A G x z * dg G z := by
  unfold cd
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Finset.mul_sum, dg_eq_col]

theorem row_eq (x : V) : row G x =
    63 * dg G x - dg G x ^ 2 - 828 + ∑ y, dg G y - 2 * ∑ z, A G x z * dg G z := by
  unfold row
  rw [Finset.sum_congr rfl (fun y _ => sl_pt x y)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    mul_sub, ← Finset.sum_mul, cd_row]
  have : ∑ y, A G x y = dg G x := rfl
  rw [this]
  norm_num
  ring

theorem total_row : ∑ x, row G x = ∑ x, bud (dg G x) := by
  have hsq : ∑ x, ∑ z, A G x z * dg G z = ∑ z, dg G z * dg G z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← Finset.sum_mul, dg_eq_col]
  rw [Finset.sum_congr rfl (fun x _ => row_eq x)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  unfold bud
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [sq]
  norm_num
  ring

end Slack

/-! ## Lemma 1: a red four-clique has degree sum at most 57 -/

theorem k4_pt (a b c e z : V) (hab : G.Adj a b) (hac : G.Adj a c) (hae : G.Adj a e)
    (hbc : G.Adj b c) (hbe : G.Adj b e) (hce : G.Adj c e) :
    A G a z + A G b z + A G c z + A G e z ≤ 1 +
      (A G a z * A G b z + A G a z * A G c z + A G a z * A G e z +
        A G b z * A G c z + A G b z * A G e z + A G c z * A G e z) -
      ((if z = a then 1 else 0) + (if z = b then 1 else 0) +
        (if z = c then 1 else 0) + (if z = e then 1 else 0)) := by
  by_cases za : z = a
  · subst za
    simp [A, hab.ne, hac.ne, hae.ne, hab.symm, hac.symm, hae.symm]
  by_cases zb : z = b
  · subst zb
    simp [A, hab.ne.symm, hbc.ne, hbe.ne, hab, hbc.symm, hbe.symm]
  by_cases zc : z = c
  · subst zc
    simp [A, hac.ne.symm, hbc.ne.symm, hce.ne, hac, hbc, hce.symm]
  by_cases ze : z = e
  · subst ze
    simp [A, hae.ne.symm, hbe.ne.symm, hce.ne.symm, hae, hbe, hce]
  simp only [za, zb, zc, ze, ite_false]
  unfold A
  split_ifs <;> norm_num

theorem k4 (hG : Good G) {a b c e : V} (hab : G.Adj a b) (hac : G.Adj a c) (hae : G.Adj a e)
    (hbc : G.Adj b c) (hbe : G.Adj b e) (hce : G.Adj c e) :
    dg G a + dg G b + dg G c + dg G e ≤ 57 := by
  have hs := Finset.sum_le_sum (s := univ) (fun z _ => k4_pt a b c e z hab hac hae hbc hbe hce)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
  change dg G a + dg G b + dg G c + dg G e ≤ _ + (cd G a b + cd G a c + cd G a e +
    cd G b c + cd G b e + cd G c e) - _ at hs
  have := hG.red a b hab
  have := hG.red a c hac
  have := hG.red a e hae
  have := hG.red b c hbc
  have := hG.red b e hbe
  have := hG.red c e hce
  norm_num at hs
  linarith

/-! ## Lemma 2: a heavy red edge with an independent common neighborhood

For a red edge `uv` the other vertices split into the common neighbors `W`, the private
neighbors `P` of `u` or `v`, and the set `D` of vertices adjacent to neither. -/

section Heavy

variable (G) in
/-- Indicator of the common red neighbors of `u` and `v`. -/
def iW (u v z : V) : ℤ := A G u z * A G v z

variable (G) in
/-- Indicator of the red neighbors of `u` other than `v` that are not adjacent to `v`. -/
def iU (u v z : V) : ℤ := A G u z * (1 - A G v z) - if z = v then 1 else 0

variable (G) in
/-- Indicator of the vertices adjacent to neither `u` nor `v`. -/
def iD (u v z : V) : ℤ := (1 - A G u z) * (1 - A G v z)

theorem partition (u v z : V) : (if z = u then 1 else 0) + (if z = v then 1 else 0) +
    iW G u v z + iU G u v z + iU G v u z + iD G u v z = 1 := by
  unfold iW iU iD
  ring

theorem iU_nonneg {u v : V} (huv : G.Adj u v) (z : V) : 0 ≤ iU G u v z := by
  unfold iU
  by_cases h : z = v
  · subst h; simp [A_of_adj huv, A_self]
  · simp only [h, ite_false]; unfold A; split_ifs <;> norm_num

theorem iD_nonneg (u v z : V) : 0 ≤ iD G u v z := by
  unfold iD; unfold A; split_ifs <;> norm_num

theorem iW_nonneg (u v z : V) : 0 ≤ iW G u v z := mul_nonneg (A_nonneg u z) (A_nonneg v z)

theorem sum_iW (u v : V) : ∑ z, iW G u v z = cd G u v := rfl

theorem sum_iU {u v : V} : ∑ z, iU G u v z = dg G u - cd G u v - 1 := by
  unfold iU
  simp only [Finset.sum_sub_distrib, mul_sub, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rfl

theorem sum_iD (u v : V) :
    ∑ z, iD G u v z = 37 - dg G u - dg G v + cd G u v := by
  have h := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun z _ => partition (G := G) u v z)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, sum_iW, sum_iU] at h
  rw [cd_symm v u] at h
  norm_num at h
  linarith

/-- A common neighbor `w` has at most three red neighbors among the private neighbors of `u`. -/
theorem private_le (hG : Good G) {u v w : V} (hw : G.Adj u w)
    (hwv : G.Adj v w) : ∑ z, iU G u v z * A G w z ≤ 3 := by
  have pt : ∀ z, ((if z = v then 1 else 0) + iU G u v z) * A G w z ≤ A G u z * A G w z := by
    intro z
    have e : (if z = v then (1 : ℤ) else 0) + iU G u v z = A G u z - A G u z * A G v z := by
      unfold iU; ring
    rw [e, sub_mul]
    linarith [mul_nonneg (mul_nonneg (A_nonneg (G := G) u z) (A_nonneg (G := G) v z))
      (A_nonneg (G := G) w z)]
  have hs := Finset.sum_le_sum (s := univ) (fun z _ => pt z)
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hs
  have h1 : A G w v = 1 := A_of_adj hwv.symm
  have h2 := hG.red u w hw
  unfold cd at h2
  linarith

variable (G) in
/-- The number of common red neighbors of `w` and `w'` among the private neighbors of `u`
or `v`; for `w = w'` it counts the red neighbors of `w` there. -/
def cross (u v w w' : V) : ℤ := ∑ z, (iU G u v z + iU G v u z) * A G w z * A G w' z

theorem cross_nonneg {u v : V} (huv : G.Adj u v) (w w' : V) : 0 ≤ cross G u v w w' :=
  Finset.sum_nonneg (fun z _ => mul_nonneg (mul_nonneg
    (add_nonneg (iU_nonneg huv z) (iU_nonneg huv.symm z)) (A_nonneg w z)) (A_nonneg w' z))

theorem cross_self_le (hG : Good G) {u v w : V} (hw : G.Adj u w) (hwv : G.Adj v w) :
    cross G u v w w ≤ 6 := by
  have h1 := private_le hG hw hwv
  have h2 := private_le hG hwv hw
  have e : cross G u v w w = ∑ z, iU G u v z * A G w z + ∑ z, iU G v u z * A G w z := by
    unfold cross
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [mul_assoc, A_sq]
    ring
  omega

/-- With an independent common neighborhood, a common neighbor `w` has its red neighbors
at `u`, `v`, the private neighbors and `D`. -/
theorem deg_split {u v w : V} (huv : G.Adj u v)
    (hind : ∀ w w', G.Adj u w → G.Adj v w → G.Adj u w' → G.Adj v w' → ¬ G.Adj w w')
    (hw : G.Adj u w) (hwv : G.Adj v w) :
    dg G w = 2 + cross G u v w w + ∑ z, iD G u v z * A G w z := by
  have pt : ∀ z, A G w z = (if z = u then 1 else 0) + (if z = v then 1 else 0) +
      (iU G u v z + iU G v u z) * A G w z * A G w z + iD G u v z * A G w z := by
    intro z
    by_cases hzu : z = u
    · subst hzu
      simp [iU, iD, A, hw.symm, huv.symm]
    by_cases hzv : z = v
    · subst hzv
      simp [iU, iD, A, hwv.symm, huv]
    by_cases a1 : G.Adj u z <;> by_cases a2 : G.Adj v z <;> by_cases a3 : G.Adj w z
    · exact absurd a3 (hind w z hw hwv a1 a2)
    all_goals simp [iU, iD, A, a1, a2, a3, hzu, hzv]
  have hs := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun z _ => pt z)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  unfold cross dg
  linarith

/-- Two different common neighbors leave at least 21 units for the private overlaps. -/
theorem pair_bound (hG : Good G) {u v w w' : V} (huv : G.Adj u v)
    (hind : ∀ w w', G.Adj u w → G.Adj v w → G.Adj u w' → G.Adj v w' → ¬ G.Adj w w')
    (hw : G.Adj u w) (hwv : G.Adj v w) (hw' : G.Adj u w') (hwv' : G.Adj v w') (hne : w ≠ w') :
    cross G u v w w' + 21 ≤ cross G u v w w + cross G u v w' w' + ∑ z, iD G u v z := by
  have pt : ∀ z, (if z = u then 1 else 0) + (if z = v then 1 else 0) +
      (iU G u v z + iU G v u z) * A G w z * A G w' z +
      iD G u v z * (A G w z + A G w' z - 1) ≤ A G w z * A G w' z := by
    intro z
    by_cases hzu : z = u
    · subst hzu
      simp [iU, iD, A, hw.symm, hw'.symm, huv.symm]
    by_cases hzv : z = v
    · subst hzv
      simp [iU, iD, A, hwv.symm, hwv'.symm, huv]
    simp only [iU, iD, hzu, hzv, ite_false]
    unfold A
    split_ifs <;> norm_num
  have hs := Finset.sum_le_sum (s := univ) (fun z _ => pt z)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_sub, mul_add, mul_one, Finset.sum_sub_distrib] at hs
  have hb := hG.blue w w' hne (hind w w' hw hwv hw' hwv')
  rw [deg_split huv hind hw hwv, deg_split huv hind hw' hwv'] at hb
  unfold cd at hb
  unfold cross at *
  linarith

/-- **Lemma 2.** A red edge with degree sum at least 32 and at least two common red neighbors
has two adjacent common red neighbors. -/
theorem heavy_clique (hG : Good G) {u v : V} (huv : G.Adj u v) (hs : 32 ≤ dg G u + dg G v)
    (hk : 2 ≤ cd G u v) :
    ∃ w w', G.Adj u w ∧ G.Adj v w ∧ G.Adj u w' ∧ G.Adj v w' ∧ G.Adj w w' := by
  by_contra hcon
  have hind : ∀ w w', G.Adj u w → G.Adj v w → G.Adj u w' → G.Adj v w' → ¬ G.Adj w w' := by
    intro w w' a b c d e
    exact hcon ⟨w, w', a, b, c, d, e⟩
  -- two different common neighbors
  have hk' := hk
  rw [cd_eq_card] at hk'
  obtain ⟨w0, h0, w1, h1, h01⟩ := Finset.one_lt_card.mp
    (show 1 < (univ.filter fun z => G.Adj u z ∧ G.Adj v z).card by omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
  have hk4 := hG.red u v huv
  have hD := sum_iD (G := G) u v
  have p0 := pair_bound hG huv hind h0.1 h0.2 h1.1 h1.2 h01
  have c0 := cross_self_le hG h0.1 h0.2
  have c1 := cross_self_le hG h1.1 h1.2
  have x01 := cross_nonneg huv w0 w1
  -- the equality case: degree sum 32, four common neighbors, `|D| = 9`
  have hs32 : dg G u + dg G v = 32 := by linarith
  have hk4' : cd G u v = 4 := by linarith
  have selfW : ∀ w, G.Adj u w → G.Adj v w → cross G u v w w = 6 := by
    intro w hw hwv
    have cw := cross_self_le hG hw hwv
    by_cases e0 : w = w0
    · subst e0; linarith
    · have := pair_bound hG huv hind hw hwv h0.1 h0.2 e0
      have := cross_nonneg huv w w0
      linarith
  have crossW : ∀ w w', G.Adj u w → G.Adj v w → G.Adj u w' → G.Adj v w' → w ≠ w' →
      cross G u v w w' = 0 := by
    intro w w' hw hwv hw' hwv' hne
    have := pair_bound hG huv hind hw hwv hw' hwv' hne
    have := selfW w hw hwv
    have := selfW w' hw' hwv'
    have := cross_nonneg huv w w'
    linarith
  -- count the private neighbors through the common neighbors
  let iP : V → ℤ := fun z => iU G u v z + iU G v u z
  let m : V → ℤ := fun z => ∑ w, iW G u v w * A G w z
  have iW01 : ∀ w, iW G u v w = 0 ∨ (iW G u v w = 1 ∧ G.Adj u w ∧ G.Adj v w) := by
    intro w
    unfold iW A
    by_cases a : G.Adj u w <;> by_cases b : G.Adj v w <;> simp [a, b]
  have first : ∑ z, iP z * m z = 6 * cd G u v := by
    have e : ∑ z, iP z * m z = ∑ w, iW G u v w * cross G u v w w := by
      simp only [m, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      unfold cross
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [mul_assoc _ (A G w z), A_sq]
      ring
    rw [e, ← sum_iW, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rcases iW01 w with h | ⟨h, hw, hwv⟩
    · simp [h]
    · rw [h, selfW w hw hwv]; ring
  have second : ∑ z, iP z * m z * m z = 6 * cd G u v := by
    have e : ∑ z, iP z * m z * m z =
        ∑ w, ∑ w', iW G u v w * iW G u v w' * cross G u v w w' := by
      have pt : ∀ z, iP z * m z * m z =
          ∑ w, ∑ w', iW G u v w * iW G u v w' * (iP z * A G w z * A G w' z) := by
        intro z
        simp only [m]
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w' _ => ?_)
        ring
      rw [Finset.sum_congr rfl (fun z _ => pt z), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w' _ => ?_)
      unfold cross
      rw [Finset.mul_sum]
    rw [e, ← sum_iW, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.sum_eq_single w]
    · rcases iW01 w with h | ⟨h, hw, hwv⟩
      · simp [h]
      · rw [h, selfW w hw hwv]; ring
    · intro w' _ hne
      rcases iW01 w with h | ⟨h, hw, hwv⟩
      · simp [h]
      rcases iW01 w' with h' | ⟨h', hw', hwv'⟩
      · simp [h']
      rw [crossW w w' hw hwv hw' hwv' (Ne.symm hne)]
      ring
    · simp
  have pt : ∀ z, 2 * (iP z * m z) ≤ iP z + iP z * m z * m z := by
    intro z
    have hp : 0 ≤ iP z := add_nonneg (iU_nonneg huv z) (iU_nonneg huv.symm z)
    nlinarith [mul_nonneg hp (sq_nonneg (m z - 1))]
  have hsum := Finset.sum_le_sum (s := univ) (fun z _ => pt z)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, first, second] at hsum
  have hP : ∑ z, iP z = dg G u + dg G v - 2 * cd G u v - 2 := by
    simp only [iP, Finset.sum_add_distrib, sum_iU, cd_symm v u]
    ring
  rw [hP] at hsum
  linarith

end Heavy

/-! ## Lemma 3: charging the heavy edges -/

section Charge

/-- A heavy red edge with two or more common red neighbors lies in the red neighborhood
of a vertex of degree at most 12 (Lemmas 1 and 2). -/
theorem exceptional (hG : Good G) {u v : V} (huv : G.Adj u v) (hs : 32 ≤ dg G u + dg G v)
    (hk : 2 ≤ cd G u v) : ∃ z, G.Adj u z ∧ G.Adj v z ∧ dg G z ≤ 12 := by
  obtain ⟨w, w', hw, hwv, hw', hwv', hww⟩ := heavy_clique hG huv hs hk
  have := k4 hG huv hw hw' hwv hwv' hww
  by_cases h : dg G w ≤ 12
  · exact ⟨w, hw, hwv, h⟩
  · exact ⟨w', hw', hwv', by linarith⟩

variable (G) in
/-- Indicator of a heavy red ordered pair: red, with degree sum at least 32. -/
def heavy (x y : V) : ℤ := if 32 ≤ dg G x + dg G y then A G x y else 0

variable (G) in
/-- Indicator of a vertex of degree at most 12. -/
def low (z : V) : ℤ := if dg G z ≤ 12 then 1 else 0

theorem low_nonneg (z : V) : 0 ≤ low G z := by unfold low; split_ifs <;> norm_num

theorem charge_pt (hG : Good G) (x y : V) :
    3 * heavy G x y ≤ sl G x y + 3 * ∑ z, A G x y * (low G z * (A G x z * A G y z)) := by
  have hterm : ∀ z, 0 ≤ A G x y * (low G z * (A G x z * A G y z)) := fun z =>
    mul_nonneg (A_nonneg x y) (mul_nonneg (low_nonneg z) (mul_nonneg (A_nonneg x z)
      (A_nonneg y z)))
  have hnn := Finset.sum_nonneg (s := univ) (fun z _ => hterm z)
  have hsl := sl_nonneg hG x y
  unfold heavy
  split_ifs with hh
  · by_cases ha : G.Adj x y
    · have h1 : A G x y = 1 := A_of_adj ha
      by_cases hc : cd G x y ≤ 1
      · have e : sl G x y = 4 - cd G x y := by simp [sl, ha.ne, ha]
        have := cd_nonneg (G := G) x y
        linarith
      · obtain ⟨z, hxz, hyz, hz⟩ := exceptional hG ha hh (by linarith)
        have hone : A G x y * (low G z * (A G x z * A G y z)) = 1 := by
          simp [A_of_adj ha, A_of_adj hxz, A_of_adj hyz, low, hz]
        have := Finset.single_le_sum (s := univ) (fun z _ => hterm z) (Finset.mem_univ z)
        linarith
    · have h0 : A G x y = 0 := A_of_not ha
      linarith
  · linarith

/-- **Lemma 3** (ordered form): three times the number of heavy ordered pairs is at most
the degree budget plus 144 per vertex of degree at most 12. -/
theorem charge (hG : Good G) :
    3 * ∑ x, ∑ y, heavy G x y ≤ ∑ x, bud (dg G x) + 144 * ∑ z, low G z := by
  have h1 := Finset.sum_le_sum (s := univ) (fun x _ =>
    Finset.sum_le_sum (s := univ) (fun y _ => charge_pt hG x y))
  have e0 : ∑ x, ∑ y, 3 * heavy G x y = 3 * ∑ x, ∑ y, heavy G x y := by
    simp only [Finset.mul_sum]
  have e1 : ∑ x, ∑ y, (sl G x y + 3 * ∑ z, A G x y * (low G z * (A G x z * A G y z))) =
      ∑ x, ∑ y, sl G x y + 3 * ∑ x, ∑ y, ∑ z, A G x y * (low G z * (A G x z * A G y z)) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [e0, e1] at h1
  have hrow : ∑ x, ∑ y, sl G x y = ∑ x, bud (dg G x) := total_row
  -- the exceptional pairs lie in neighborhoods of low vertices
  have hz : ∀ z x, ∑ y, A G x y * (low G z * (A G x z * A G y z)) ≤ 4 * (low G z * A G x z) := by
    intro z x
    have e : ∑ y, A G x y * (low G z * (A G x z * A G y z)) =
        low G z * A G x z * cd G x z := by
      unfold cd
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [A_symm y z]
      ring
    rw [e]
    by_cases ha : G.Adj x z
    · have := hG.red x z ha
      have := low_nonneg (G := G) z
      rw [A_of_adj ha]
      nlinarith
    · rw [A_of_not ha]; simp
  have h2 : ∑ x, ∑ y, ∑ z, A G x y * (low G z * (A G x z * A G y z)) ≤
      ∑ z, 4 * (low G z * dg G z) := by
    calc ∑ x, ∑ y, ∑ z, A G x y * (low G z * (A G x z * A G y z))
        = ∑ z, ∑ x, ∑ y, A G x y * (low G z * (A G x z * A G y z)) := by
          rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
      _ ≤ ∑ z, ∑ x, 4 * (low G z * A G x z) :=
          Finset.sum_le_sum (fun z _ => Finset.sum_le_sum (fun x _ => hz z x))
      _ = ∑ z, 4 * (low G z * dg G z) := by
          refine Finset.sum_congr rfl (fun z _ => ?_)
          rw [← Finset.mul_sum, ← Finset.mul_sum, dg_eq_col]
  have h3 : ∑ z, 4 * (low G z * dg G z) ≤ 48 * ∑ z, low G z := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun z _ => ?_)
    unfold low
    split_ifs with h
    · linarith
    · simp
  linarith

end Charge

/-! ## Section 5: the degree histogram -/

section Global

/-- Indicator of `d ≤ 15` (the low class). -/
def i15 (d : ℤ) : ℤ := if d ≤ 15 then 1 else 0
/-- Indicator of `d ≥ 17`. -/
def i17 (d : ℤ) : ℤ := if 17 ≤ d then 1 else 0
/-- Indicator of `d ≤ 12`. -/
def i12 (d : ℤ) : ℤ := if d ≤ 12 then 1 else 0
/-- Indicator of `d = 13`. -/
def i13 (d : ℤ) : ℤ := if d = 13 then 1 else 0
/-- Indicator of `d = 14`. -/
def i14 (d : ℤ) : ℤ := if d = 14 then 1 else 0
/-- Indicator of `d ≤ 14`. -/
def i14le (d : ℤ) : ℤ := if d ≤ 14 then 1 else 0

theorem sum_le_of_pt {f g : ℤ → ℤ} (h : ∀ d : ℤ, 0 ≤ d → d ≤ 36 → f d ≤ g d) :
    ∑ x, f (dg G x) ≤ ∑ x, g (dg G x) :=
  Finset.sum_le_sum (fun x _ => h _ (dg_nonneg x) (dg_le x))

theorem sum_eq_of_pt {f g : ℤ → ℤ} (h : ∀ d : ℤ, 0 ≤ d → d ≤ 36 → f d = g d) :
    ∑ x, f (dg G x) = ∑ x, g (dg G x) :=
  Finset.sum_congr rfl (fun x _ => h _ (dg_nonneg x) (dg_le x))

variable (G) in
/-- The number of red neighbors of `x` in the high class (degree at least 16). -/
def ehi (x : V) : ℤ := ∑ y, A G x y * (1 - i15 (dg G y))

theorem ehi_le (x : V) : ehi G x ≤ dg G x := by
  refine Finset.sum_le_sum (fun y _ => ?_)
  have := A_nonneg (G := G) x y
  unfold i15; split_ifs <;> simp [this]

/-- Ordered heavy pairs include the ordered red pairs inside the high class. -/
theorem heavy_ge_high :
    ∑ x, (1 - i15 (dg G x)) * dg G x - ∑ x, i15 (dg G x) * ehi G x ≤
      ∑ x, ∑ y, heavy G x y := by
  have pt : ∀ x y, (1 - i15 (dg G x)) * (A G x y * (1 - i15 (dg G y))) ≤ heavy G x y := by
    intro x y
    have := A_nonneg (G := G) x y
    unfold heavy i15
    split_ifs <;> linarith
  have h1 : ∑ x, (1 - i15 (dg G x)) * ehi G x ≤ ∑ x, ∑ y, heavy G x y := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    unfold ehi
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun y _ => pt x y)
  have h2 : ∑ x, ehi G x = ∑ x, (1 - i15 (dg G x)) * dg G x := by
    unfold ehi
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.sum_mul, dg_eq_col, mul_comm]
  have h3 : ∑ x, (1 - i15 (dg G x)) * ehi G x =
      ∑ x, ehi G x - ∑ x, i15 (dg G x) * ehi G x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  linarith

/-- Every red edge at a vertex of degree at least 17 is heavy unless its other end has
degree at most 14. -/
theorem heavy_ge_r :
    ∑ x, i17 (dg G x) * dg G x - (∑ x, i17 (dg G x)) * (∑ y, i14le (dg G y)) ≤
      ∑ x, ∑ y, heavy G x y := by
  have row : ∀ x, i17 (dg G x) * (dg G x - ∑ y, i14le (dg G y)) ≤ ∑ y, heavy G x y := by
    intro x
    unfold i17
    split_ifs with hx
    · have pt : ∀ y, A G x y - i14le (dg G y) ≤ heavy G x y := by
        intro y
        have := A_nonneg (G := G) x y
        have := A_le_one (G := G) x y
        unfold heavy i14le
        split_ifs <;> linarith
      have := Finset.sum_le_sum (s := univ) (fun y _ => pt y)
      rw [Finset.sum_sub_distrib] at this
      change dg G x - _ ≤ _ at this
      linarith
    · simp only [zero_mul]
      exact Finset.sum_nonneg (fun y _ => by
        unfold heavy; split_ifs
        · exact A_nonneg x y
        · exact le_refl 0)
  have := Finset.sum_le_sum (s := univ) (fun x _ => row x)
  have e : ∑ x, i17 (dg G x) * (dg G x - ∑ y, i14le (dg G y)) =
      ∑ x, i17 (dg G x) * dg G x - (∑ x, i17 (dg G x)) * (∑ y, i14le (dg G y)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  linarith

/-- The degree sum is even. -/
theorem deg_sum_even : ∃ k : ℤ, ∑ x, dg G x = 2 * k := by
  refine ⟨(G.edgeFinset.card : ℤ), ?_⟩
  have h := G.sum_degrees_eq_twice_card_edges
  have e : ∀ x, dg G x = (G.degree x : ℤ) := by
    intro x
    unfold dg A
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter,
      Finset.natCast_card_filter]
  rw [Finset.sum_congr rfl (fun x _ => e x)]
  exact_mod_cast h

/-- **Section 5.4.** In the last histogram a vertex of degree 15 has at most seven red
neighbors of degree 16. -/
theorem ehi_le_seven (hG : Good G) (hall : ∀ z, 15 ≤ dg G z ∧ dg G z ≤ 16)
    (hsum : ∑ y, dg G y = 572) {x : V} (hx : dg G x = 15) : ehi G x ≤ 7 := by
  have hr := row_nonneg hG x
  rw [row_eq, hsum, hx] at hr
  have pt : ∀ z, 15 * A G x z + A G x z * (1 - i15 (dg G z)) ≤ A G x z * dg G z := by
    intro z
    have := A_nonneg (G := G) x z
    rcases (show dg G z = 15 ∨ dg G z = 16 by have := hall z; omega) with h | h <;>
      simp [h, i15] <;> linarith
  have := Finset.sum_le_sum (s := univ) (fun z _ => pt z)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
  change 15 * dg G x + ehi G x ≤ _ at this
  rw [hx] at this
  linarith

/-- No coloring of `K₃₇` satisfies both page caps. -/
theorem false_of_good (hG : Good G) : False := by
  -- the budget and the charging lemma
  have hT0 : 0 ≤ ∑ x, bud (dg G x) := by
    rw [← total_row]
    exact Finset.sum_nonneg (fun x _ => row_nonneg hG x)
  have hC := charge hG
  have hlow : ∑ z, low G z = ∑ z, i12 (dg G z) := rfl
  rw [hlow] at hC
  have hHH := heavy_ge_high (G := G)
  have hR := heavy_ge_r (G := G)
  have hE : ∑ x, i15 (dg G x) * ehi G x ≤ ∑ x, i15 (dg G x) * dg G x :=
    Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ehi_le x)
      (by unfold i15; split_ifs <;> norm_num))
  -- per-vertex inequalities, summed
  have F1 := sum_le_of_pt (G := G) (f := bud)
    (g := fun d => 4 - 7 * i15 d + i17 d - 57 * i12 d - 32 * i13 d - 13 * i14 d)
    (by intro d h0 h1; interval_cases d <;> norm_num [bud, i15, i17, i12, i13, i14])
  have F2 := sum_le_of_pt (G := G) (f := fun d => 16 - 16 * i15 d + i17 d)
    (g := fun d => (1 - i15 d) * d)
    (by intro d h0 h1; interval_cases d <;> norm_num [i15, i17])
  have F2' := sum_le_of_pt (G := G) (f := fun d => (1 - i15 d) * d)
    (g := fun d => 16 - 16 * i15 d + 20 * i17 d)
    (by intro d h0 h1; interval_cases d <;> norm_num [i15, i17])
  have F3 := sum_le_of_pt (G := G) (f := fun d => i15 d * d)
    (g := fun d => 15 * i15 d - 3 * i12 d - 2 * i13 d - i14 d)
    (by intro d h0 h1; interval_cases d <;> norm_num [i15, i12, i13, i14])
  have F3' := sum_le_of_pt (G := G) (f := fun d => 15 * i15 d - 15 * i12 d - 2 * i13 d - i14 d)
    (g := fun d => i15 d * d)
    (by intro d h0 h1; interval_cases d <;> norm_num [i15, i12, i13, i14])
  have F4 := sum_le_of_pt (G := G) (f := fun d => 17 * i17 d) (g := fun d => i17 d * d)
    (by intro d h0 h1; interval_cases d <;> norm_num [i17])
  have F5 := sum_le_of_pt (G := G) (f := fun d => i12 d + i13 d + i14 d + i17 d)
    (g := fun d => 1)
    (by intro d h0 h1; interval_cases d <;> norm_num [i12, i13, i14, i17])
  have F6 := sum_le_of_pt (G := G) (f := fun d => i12 d + i13 d + i14 d) (g := fun d => i15 d)
    (by intro d h0 h1; interval_cases d <;> norm_num [i12, i13, i14, i15])
  have F7 := sum_le_of_pt (G := G) (f := fun d => i17 d) (g := fun d => 1 - i15 d)
    (by intro d h0 h1; interval_cases d <;> norm_num [i17, i15])
  have E1 := sum_eq_of_pt (G := G) (f := fun d => i14le d) (g := fun d => i12 d + i13 d + i14 d)
    (by intro d h0 h1; interval_cases d <;> norm_num [i14le, i12, i13, i14])
  have E2 := sum_eq_of_pt (G := G) (f := fun d => d) (g := fun d => (1 - i15 d) * d + i15 d * d)
    (by intro d h0 h1; ring)
  have N := fun (f : ℤ → ℤ) (hf : ∀ d, 0 ≤ f d) =>
    Finset.sum_nonneg (s := univ) (fun x _ => hf (dg G x))
  have N12 := N i12 (fun d => by unfold i12; split_ifs <;> norm_num)
  have N13 := N i13 (fun d => by unfold i13; split_ifs <;> norm_num)
  have N14 := N i14 (fun d => by unfold i14; split_ifs <;> norm_num)
  have N17 := N i17 (fun d => by unfold i17; split_ifs <;> norm_num)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    at F1 F2 F2' F3 F3' F4 F5 F6 F7 E1 E2 hHH
  obtain ⟨k, hk⟩ := deg_sum_even (G := G)
  -- name the aggregate quantities
  generalize hTdef : ∑ x, bud (dg G x) = T at *
  generalize hMdef : ∑ x, ∑ y, heavy G x y = M at *
  generalize hLdef : ∑ x, i15 (dg G x) = L at *
  generalize hRdef : ∑ x, i17 (dg G x) = R at *
  generalize hqdef : ∑ x, i12 (dg G x) = q at *
  generalize hadef : ∑ x, i13 (dg G x) = a at *
  generalize hbdef : ∑ x, i14 (dg G x) = b at *
  generalize hDHdef : ∑ x, (1 - i15 (dg G x)) * dg G x = DH at *
  generalize hDLdef : ∑ x, i15 (dg G x) * dg G x = DL at *
  generalize hC14 : ∑ x, i14le (dg G x) = C14 at *
  generalize hX : ∑ x, i15 (dg G x) * ehi G x = X at *
  -- Sections 5.1–5.3
  have hq : q = 0 := by omega
  have hab : a + b ≤ 2 := by omega
  have hRC : R * C14 ≤ 2 * R := by
    have : C14 ≤ 2 := by omega
    nlinarith
  have hR0 : R = 0 := by omega
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  have hL : L = 20 := by omega
  -- Section 5.4: every degree is 15 or 16, and the row count
  have zero : ∀ f : ℤ → ℤ, (∀ d, 0 ≤ f d) → ∑ x, f (dg G x) = 0 → ∀ x, f (dg G x) = 0 :=
    fun f hf h x => (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hf (dg G y))).mp h x
      (Finset.mem_univ x)
  have z12 := zero i12 (fun d => by unfold i12; split_ifs <;> norm_num) (by omega)
  have z13 := zero i13 (fun d => by unfold i13; split_ifs <;> norm_num) (by omega)
  have z14 := zero i14 (fun d => by unfold i14; split_ifs <;> norm_num) (by omega)
  have z17 := zero i17 (fun d => by unfold i17; split_ifs <;> norm_num) (by omega)
  have hall : ∀ z, 15 ≤ dg G z ∧ dg G z ≤ 16 := by
    intro z
    have a12 := z12 z
    have a13 := z13 z
    have a14 := z14 z
    have a17 := z17 z
    unfold i12 at a12
    unfold i13 at a13
    unfold i14 at a14
    unfold i17 at a17
    split_ifs at a12 a13 a14 a17 <;> omega
  have hsum : ∑ y, dg G y = 572 := by omega
  have hX7 : X ≤ 7 * L := by
    rw [← hX, ← hLdef, Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    unfold i15
    split_ifs with h
    · have := ehi_le_seven hG hall hsum (show dg G x = 15 by have := hall x; omega)
      linarith
    · simp
  omega

end Global

/-- Every red-blue coloring of the complete graph on 37 vertices contains a red five-page
book or a blue thirteen-page book: `R(B₅, B₁₃) ≤ 37`. -/
theorem book_ramsey_5_13_upper : BookRamsey.UpperBound 5 13 37 := by
  classical
  intro G
  by_cases hr : BookRamsey.HasBook G 5
  · exact Or.inl hr
  · right
    by_contra hb
    exact false_of_good (good_of hr hb)

end LeapsInBounds.Proofs.BookRamsey513
