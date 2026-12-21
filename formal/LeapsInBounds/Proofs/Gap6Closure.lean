import LeapsInBounds.Proofs.BurndownWeapons
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases

open Finset
namespace UniversalCompass.BookGraph

variable {N m n : ℕ}

private theorem even_sym (M : Fin N → Fin N → ℤ)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 0) :
    Even (∑ i, ∑ j, M i j) := by
  let f := fun i j => if i < j then M i j else 0
  have he (i j) : M i j = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, h.not_gt]
    · subst j; simp [f, hd]
    · simp [f, h, h.not_gt, hs j i]
  refine ⟨∑ i, ∑ j, f i j, ?_⟩
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]

private theorem red_parity (G : BookGraph N m n) (z : Fin N) :
    Even (G.deg z * (m - 1 : ℤ) - ∑ v, G.A z v * G.E z v) := by
  unfold deg
  rw [sum_mul, ← sum_sub_distrib]
  have h (v) : G.A z v * (m - 1 : ℤ) - G.A z v * G.E z v =
      ∑ w, G.A z v * (G.A z w * G.A w v) := by
    rw [← mul_sum]
    rcases G.zero_one z v with hv | hv
    · simp [hv]
    have hn : z ≠ v := by
      rintro rfl
      simp [G.loopless] at hv
    simp [E, hv, hn, A2]
  simp_rw [h]
  apply even_sym
  · intro i j
    rw [G.symm j i]; ring
  · intro i
    simp [G.loopless]

private theorem red_odd (hm : Even m) (G : BookGraph N m n) (z : Fin N)
    (hd : Odd (G.deg z)) : Odd (∑ v, G.A z v * G.E z v) := by
  have hm' := Int.even_iff.mp ((Int.even_coe_nat m).mpr hm)
  have ho := Int.odd_iff.mp (hd.mul (show Odd ((m : ℤ) - 1) from Int.odd_iff.mpr (by omega)))
  have he := Int.even_iff.mp (red_parity G z)
  exact Int.odd_iff.mpr (by omega)

private lemma two_terms {α : Type} [DecidableEq α] {s : Finset α} {f : α → ℤ}
    (h : ∀ i ∈ s, 0 ≤ f i) {i j : α} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    f i + f j ≤ ∑ k ∈ s, f k := by
  rw [← add_sum_erase _ _ hi]
  exact add_le_add_right (single_le_sum (f := f) (fun k hk => h k (mem_of_mem_erase hk))
    (mem_erase.mpr ⟨ne.symm, hj⟩)) _

private lemma eqrow {α : Type} {s : Finset α} {f g : α → ℤ}
    (h : ∀ i ∈ s, f i ≤ g i) (hs : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i)
    {i : α} (hi : i ∈ s) : f i = g i := by
  have b := single_le_sum (s := s) (f := fun j => g j - f j)
    (fun j hj => sub_nonneg.mpr (h j hj)) hi
  rw [sum_sub_distrib] at b
  have := h i hi
  omega

private lemma row0 {α : Type} {s : Finset α} {f : α → ℤ}
    (h : ∀ i ∈ s, 0 ≤ f i) (hs : ∑ i ∈ s, f i = 0)
    {i : α} (hi : i ∈ s) : f i = 0 :=
  le_antisymm ((single_le_sum h hi).trans hs.le) (h i hi)

variable (G : BookGraph (4*m + 13) m (m + 6))
local notation "V" => Fin (4*m + 13)
local notation "p" => (2*(m : ℤ) + 5)
local notation "vN" => (4*(m : ℤ) + 13)

private lemma a0 (i j : V) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
private lemma ed (i : V) : G.E i i = 0 := by simp [E]
private lemma dx (i : V) : G.deg i = p + G.x p i := by unfold x; ring

private lemma params :
    G.bC p = m + 4 ∧ G.aC p = 5 ∧ G.hC p = m + 1 ∧ G.cC p = 3 ∧ G.LC p = -3 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma totalW : G.W = 3*(vN - G.Q p) := by
  rw [G.compass_global p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  push_cast
  ring

private lemma rowW (i : V) :
    G.w i = 3 + G.T p - 3*G.x p i - G.x p i ^ 2 - 2*G.S p i := by
  rw [G.compass_row p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  ring

private lemma aw (i : V) : 2 * (∑ j, G.A i j * G.w j) =
    3*vN + 12 - vN * G.x p i - 9 * G.x p i ^ 2 - 2 * G.x p i ^ 3 +
    G.T p - 4 * G.Q p + 2 * G.U p i - (7 + 2 * G.x p i) * G.w i + 4 * G.R p i := by
  obtain ⟨hb, ha, hh, hc, hl⟩ := G.params
  rw [G.two_Aw_identity p, hb, ha, hh, hc, hl]
  ring

private lemma oddT : G.T p % 2 = 1 := by
  have he := Int.even_iff.mp (even_sym G.A G.symm G.loopless)
  change (∑ i, G.deg i) % 2 = 0 at he
  have ho := Int.odd_iff.mp ((show Odd (↑(4*m + 13) : ℤ) from Int.odd_iff.mpr (by omega)).mul
    (show Odd p from Int.odd_iff.mpr (by omega)))
  simp only [T, x, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  omega

private lemma evenW (i : V) : G.w i % 2 = 0 := by
  have he := Int.even_iff.mp (Int.even_mul_succ_self (G.x p i))
  have hs : G.x p i * (G.x p i + 1) = G.x p i ^ 2 + G.x p i := by ring
  rw [G.rowW]
  have := G.oddT
  omega

private lemma redBound (i j : V) (a : G.A i j = 1) (le : G.x p j ≤ G.x p i) :
    (G.x p i - G.x p j)*(5 + G.x p i + G.x p j) ≤ G.w i + G.w j := by
  have ne : i ≠ j := by rintro rfl; rw [G.loopless] at a; omega
  have c := G.commutator_eq p i j
  rw [G.A2_eq p, if_neg ne, a, (G.params).1, (G.params).2.1, (G.params).2.2.1] at c
  have b : -(G.w i) ≤ ∑ k, (G.A i k * G.E k j - G.E i k * G.A k j) := by
    rw [w, ← sum_neg_distrib]
    apply sum_le_sum
    intro k _
    rcases G.zero_one i k with h|h <;> rcases G.zero_one k j with e|e <;>
      rw [h,e] <;> linarith [G.E_nonneg i k, G.E_nonneg k j]
  nlinarith only [c, b, G.rowW i, G.rowW j, mul_nonneg (sub_nonneg.mpr le) (G.E_nonneg i j)]

private lemma floorZ (hm : Even m) (i : V) (hi : G.x p i = 0) : 2 ≤ G.w i :=
  even_gap6_red_deficit_parity_w_ge_2 hm G i (sub_eq_zero.mp hi)

private lemma cost (hm : Even m) (i : V) : 0 ≤ 3 * G.x p i ^ 2 + G.w i - 2 := by
  by_cases h : G.x p i = 0
  · have := G.floorZ hm i h
    rw [h]; omega
  have := G.w_nonneg i
  rcases show G.x p i ≤ -1 ∨ G.x p i ≥ 1 by omega with h|h <;> nlinarith

private lemma budget : ∑ i, (3 * G.x p i ^ 2 + G.w i - 2) = vN := by
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change 3 * G.Q p + G.W - ↑(4*m+13) * 2 = _
  rw [G.totalW]; push_cast; ring

private lemma rough (hm : Even m) (ub : m ≤ 10) (i : V) :
    -4 ≤ G.x p i ∧ G.x p i ≤ 4 ∧ 3*G.x p i ^ 2 + G.w i - 2 ≤ vN := by
  have b := (single_le_sum (f := fun j => 3 * G.x p j ^ 2 + G.w j - 2)
    (fun j _ => G.cost hm j) (mem_univ i)).trans G.budget.le
  have := G.w_nonneg i
  exact ⟨by by_contra! h; nlinarith [show G.x p i ≤ -5 by omega],
    by by_contra! h; nlinarith [show G.x p i ≥ 5 by omega], b⟩

private lemma convex (a : ℤ) : 0 ≤ a^2 + a := by
  rcases show a ≤ -1 ∨ 0 ≤ a by omega with e|e <;> nlinarith

private lemma off (i : V) : G.x p i ^ 2 + G.x p i ≤ G.Q p + G.T p := by
  unfold Q T
  rw [← sum_add_distrib]
  exact single_le_sum (f := fun j => G.x p j ^ 2 + G.x p j) (fun k _ => convex _) (mem_univ i)

private lemma highSum (i : V) (mx : ∀ j, G.x p j ≤ G.x p i) :
    2 * (∑ j, G.A i j * G.w j) ≤ 3*vN + 15 - (vN+3)*G.x p i -
      10*G.x p i ^ 2 - 2*G.x p i ^ 3 + -2*G.Q p + (2*G.x p i-8)*G.w i := by
  have hr : G.R p i ≤ G.x p i * G.w i := by
    rw [w, mul_sum]
    exact sum_le_sum fun j _ => by rw [mul_comm (G.x p i)]; exact mul_le_mul_of_nonneg_left (mx j) (G.E_nonneg i j)
  have hu : G.U p i - G.S p i ≤ G.Q p - G.T p := by
    unfold U S Q T
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rcases G.zero_one i j with a|a
    · rw [a]; linarith [convex (-G.x p j)]
    · simp [a]
  linarith only [G.aw i, G.rowW i, hr, hu]

private lemma max_one (hm : Even m) (ub : m ≤ 10) (v : V) : G.x p v ≤ 1 := by
  obtain ⟨i, _, mx⟩ := exists_max_image univ (G.x p) ⟨v, mem_univ _⟩
  have h := G.highSum i (fun j => mx j (mem_univ _))
  have nn := sum_nonneg (s := univ) (fun j _ => mul_nonneg (G.a0 i j) (G.w_nonneg j))
  have l : G.x p i ^ 2 ≤ G.Q p := single_le_sum (f := fun j => G.x p j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  apply (mx v (mem_univ _)).trans
  obtain ⟨_,u,_⟩ := G.rough hm ub i
  have w := G.w_nonneg i
  by_contra! e
  interval_cases G.x p i <;> linarith

private lemma highRegular (hm : Even m) (ub : m ≤ 10) (v : V) (hv : G.x p v = 1) :
    ∀ j, G.x p j = 1 := by
  have mx := G.max_one hm ub
  obtain ⟨i, hi, wi⟩ : ∃ i, G.x p i = 1 ∧ G.w i ≤ 3 := by
    by_contra! h
    have hl : 2*G.deg v + 2*G.S p v ≤ ∑ j, G.A v j * G.w j := by
      rw [deg, S, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      have := G.w_nonneg j
      have := mx j
      have := G.floorZ hm j
      have := h j
      rcases G.zero_one v j with a|a <;> rw [a] <;> omega
    have hs := G.highSum v (by rw [hv]; exact mx)
    have hc := G.rowW v
    have ho := G.off v
    rw [G.dx, hv] at hl
    rw [hv] at hs hc ho
    linarith [h v hv]
  have hr : G.R p i ≤ G.w i := sum_le_sum fun j _ =>
    mul_le_of_le_one_right (G.E_nonneg i j) (mx j)
  have hu : G.U p i - G.S p i ≤ G.Q p - G.T p := by
    unfold U S Q T
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rcases G.zero_one i j with a|a
    · rw [a]; linarith [convex (-G.x p j)]
    · simp [a]
  let f := fun j => G.A i j * G.w j + G.A i j * G.x p j ^ 2 + G.A i j * G.x p j
  have hf : ∑ j, f j ≤ ∑ j, 2 * G.A i j := by
    have hw := G.aw i
    have hc := G.rowW i
    rw [hi] at hw hc
    simp only [f, sum_add_distrib, ← mul_sum]
    change _ + G.U p i + G.S p i ≤ 2 * G.deg i
    rw [G.dx, hi]
    linarith [G.w_nonneg i]
  have edge (j : V) (a : G.A i j = 1) : 2 ≤ f j ∧ (f j = 2 → G.x p j = 1) := by
    have b := G.redBound i j a (by rw [hi]; exact mx j)
    rw [hi] at b
    have h := mx j
    have l := (G.rough hm ub j).1
    have w := G.w_nonneg j
    simp only [f, a, one_mul]
    interval_cases G.x p j <;> constructor <;> intros <;> linarith
  have lower (j : V) (_ : j ∈ univ) : 2 * G.A i j ≤ f j := by
    rcases G.zero_one i j with a|a
    · simp [f,a]
    · rw [a, mul_one]; exact (edge j a).1
  have si : G.S p i = G.deg i := by
    apply sum_congr rfl
    intro j _
    rcases G.zero_one i j with a|a
    · simp [a]
    · rw [(edge j a).2 (by rw [← eqrow lower hf (mem_univ j), a, mul_one]), mul_one]
  have ht : ∑ _ : V, (1 : ℤ) ≤ G.T p := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hc := G.rowW i
    rw [G.dx] at si
    rw [hi] at hc si
    push_cast
    linarith [G.w_nonneg i]
  exact fun j => eqrow (f := G.x p) (g := fun _ => 1) (fun k _ => mx k) ht (mem_univ j)

private lemma rLower (i : V) (b : ℤ) (hb : ∀ j, i ≠ j → b ≤ G.x p j) : b * G.w i ≤ G.R p i := by
  rw [w, R, mul_sum]
  apply sum_le_sum
  intro j _
  by_cases e : i = j
  · subst j; simp [G.ed]
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (hb j e) (G.E_nonneg i j)

-- A degree below p - 1 would force every row to have deficit at least two.
-- The remaining global deficit cannot support even one such vertex.
private lemma lowRange (hm : Even m) (size : m = 8 ∨ m = 10) (mx : ∀ j, G.x p j ≤ 0) (v : V) :
    -1 ≤ G.x p v := by
  have ub : m ≤ 10 := by omega
  by_contra! hv
  have qt : 2 ≤ G.Q p + G.T p := by
    nlinarith [G.off v, show G.x p v ≤ -2 by omega]
  have nonedge (i : V) (b : ℤ) (floor : ∀ j, 2+b*G.x p j ≤ G.w j) :
      2 * (∑ j, G.A i j * G.w j) ≤ 2 * (3*(vN-G.Q p) - G.w i -
      2*(vN - (p + G.x p i) - 1) - b*(G.T p - G.S p i - G.x p i)) := by
    have pt (j : V) : G.A i j * G.w j ≤ G.w j - 2 - b*G.x p j + 2*G.A i j +
        b*(G.A i j * G.x p j) + (if i = j then 2 + b*G.x p i - G.w i else 0) := by
      by_cases h : i = j
      · subst j; rw [if_pos rfl, G.loopless]; exact le_of_eq (by ring)
      rw [if_neg h]
      rcases G.zero_one i j with a|a <;> rw [a] <;> linarith [floor j]
    have hl := sum_le_sum (s := univ) (fun j _ => pt j)
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, if_true] at hl
    change _ ≤ G.W - ↑(4*m+13) * 2 - b*G.T p + 2*G.deg i + b*G.S p i +
      (2 + b*G.x p i - G.w i) at hl
    rw [G.totalW, G.dx] at hl
    push_cast at hl
    linarith only [hl]
  have weak (j : V) : 2 + 2*G.x p j ≤ G.w j := by
    have := G.floorZ hm j
    have := G.w_nonneg j
    have := mx j
    omega
  have us (i : V) : 0 ≤ G.U p i + G.S p i := by
    rw [U,S,← sum_add_distrib]
    exact sum_nonneg fun j _ => by rw [← mul_add]; exact mul_nonneg (G.a0 i j) (convex _)
  have all2 (i : V) : 2 ≤ G.w i := by
    by_contra! bad
    have wi : G.w i = 0 := by have := G.evenW i; have := G.w_nonneg i; omega
    have lo := (G.rough hm ub i).1
    have hi : G.x p i ≤ -1 := by have := mx i; have := G.floorZ hm i; omega
    have a := nonedge i 2 weak
    have b := G.aw i
    have c := G.rowW i
    have r := G.rLower i (-4) (fun j _ => (G.rough hm ub j).1)
    have d := us i
    rw [wi] at a b c r
    interval_cases G.x p i <;> linarith only [a,b,c,r,d,qt, Nat.cast_nonneg (α := ℤ) m]
  have budget2 : 3*G.Q p + ∑ j, (G.w j - 2) = vN := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change 3*G.Q p + (G.W - _) = _
    rw [G.totalW]; push_cast; ring
  have nn (j : V) (_ : j ∈ univ) : 0 ≤ G.w j - 2 := sub_nonneg.mpr (all2 j)
  have bound (i : V) : 3*G.Q p + G.w i - 2 ≤ vN := by
    have := single_le_sum (f := fun j => G.w j - 2) nn (mem_univ i)
    omega
  have up (i : V) : G.w i ≤ 3 - G.x p i - G.x p i ^ 2 - G.T p := by
    have hpt (j : V) : G.x p j - (if i = j then G.x p i else 0) ≤ G.A i j * G.x p j := by
      by_cases he : i = j
      · subst j; simp [G.loopless]
      rcases G.zero_one i j with a|a <;> simp [he, a, mx j]
    have hs : G.T p - G.x p i ≤ G.S p i := by
      simpa [sum_sub_distrib, T, S] using sum_le_sum (s := univ) (fun j _ => hpt j)
    linarith [G.rowW i]
  have strong (i : V) := nonedge i 0 (fun j => by simpa using all2 j)
  have min2 (i : V) : -2 ≤ G.x p i := by
    by_contra! h
    have hi := G.aw i
    have ht := G.off i
    have hc := G.rowW i
    have he := up i
    have hs := strong i
    have r := G.rLower i (-4) (fun j _ => (G.rough hm ub j).1)
    have lo := (G.rough hm ub i).1
    have hq := us i
    have hb := bound i
    interval_cases G.x p i <;> linarith only [hi,ht,hc,he,hs,r,hq,hb,ub]
  have ev : G.x p v = -2 := by have := min2 v; omega
  have lb (i : V) (hi : G.x p i = -2) :
      vN - 3 + 2*G.Q p + 2*(G.U p i + G.S p i) ≤ -4*G.R p i := by
    have a := strong i
    have b := G.aw i
    have c := G.rowW i
    rw [hi] at a b c
    linarith only [a,b,c]
  have wu := up v
  rw [ev] at wu
  by_cases h : ∃ j, v ≠ j ∧ G.x p j = -2
  · obtain ⟨j,ne,ej⟩ := h
    have pair := two_terms nn (mem_univ v) (mem_univ j) ne
    have pairq := two_terms (f := fun k => G.x p k ^ 2 + G.x p k) (fun k _ => convex _)
      (mem_univ v) (mem_univ j) ne
    rw [sum_add_distrib,ev,ej] at pairq
    change _ ≤ G.Q p + G.T p at pairq
    have r (i : V) := G.rLower i (-2) (fun k _ => min2 k)
    have b1 := lb v ev
    have b2 := lb j ej
    have h1 := r v
    have h2 := r j
    have u1 := us v
    have u2 := us j
    have w1 := G.evenW v
    have w2 := G.evenW j
    have l := G.oddT
    have ue := up j
    rw [ej] at ue
    have slack (k : V) (_ : k ∈ univ) : 0 ≤ G.A v k * G.x p k ^ 2 +
        3*(G.A v k * G.x p k) - 2*G.x p k := by
      rcases G.zero_one v k with e|e
      · rw [e]; linarith [mx k]
      · rw [e]; linarith [convex (G.x p k)]
    have cut := two_terms slack (mem_univ v) (mem_univ j) ne
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ev,ej,G.loopless] at cut
    change _ ≤ G.U p v + 3*G.S p v - 2*G.T p at cut
    have row := G.rowW v
    rw [ev] at row
    rcases G.zero_one v j with a|a <;> rw [a] at cut <;> norm_num at cut row <;> omega
  · push Not at h
    have r := G.rLower v (-1) (by intro j ne; have := h j ne; have := min2 j; omega)
    have := bound v
    have := lb v ev
    have := us v
    omega

-- The multiplicity of the larger restricted eigenvalue is the trace of its projector.
private lemma multiplicity (A : Fin N → Fin N → ℝ) (d a u : ℝ)
    (hn : (0 : ℝ) < N) (hs : 0 < a^2 + 4*(d-u))
    (diag : ∀ i, A i i = 0) (sym : ∀ i j, A i j = A j i)
    (row : ∀ i, ∑ j, A i j = d)
    (sq : ∀ i j, ∑ k, A i k * A k j = u - a*A i j + (if i = j then d-u else 0))
    (rel : d^2 + a*d = N*u + (d-u)) :
    ∃ k : ℕ, (2*(k : ℝ) - (N-1 : ℝ))^2 * (a^2+4*(d-u)) =
      ((N-1 : ℝ)*a-2*d)^2 := by
  let s := Real.sqrt (a^2+4*(d-u))
  have sp : 0 < s := Real.sqrt_pos.2 hs
  have ss : s^2 = a^2+4*(d-u) := Real.sq_sqrt hs.le
  let b := (2*d+a+s) / N
  have bn : b*N = 2*d+a+s := div_mul_cancel₀ _ hn.ne'
  have bb : b*(2*d+a-s) = 4*u := by
    apply mul_right_cancel₀ hn.ne'
    linear_combination (2*d+a-s)*bn + 4*rel - ss
  let C := fun i j => 2*A i j - b + (if i = j then a+s else 0)
  have col (j) : ∑ i, A i j = d := by rw [← row j]; exact sum_congr rfl fun i _ => sym i j
  have prod (i j k) : C i k * C k j =
      4*(A i k * A k j) - 2*b*A i k - 2*b*A k j + b^2 +
      (if i = k then (a+s)*C k j else 0) +
      (if k = j then (a+s)*(2*A i k - b) else 0) := by
    unfold C
    split_ifs <;> ring
  have mulC (i j) : ∑ k, C i k * C k j = (2*s) * C i j := by
    simp only [prod, sum_add_distrib, sum_sub_distrib, ← mul_sum, sq, col, row,
      sum_ite_eq, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold C
    split
    · linear_combination b*bn - bb - ss
    · linear_combination b*bn - bb
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (2*s)⁻¹*C i j
  have idem : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = _
    rw [← Matrix.toLin'_mul]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, mul_mul_mul_comm (2*s)⁻¹ _ (2*s)⁻¹,
      ← mul_sum, mulC]
    have nz : 2*s ≠ 0 := by positivity
    rw [mul_assoc, inv_mul_cancel_left₀ nz]
  have tr := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr idem).trace
  rw [Matrix.trace_toLin'_eq] at tr
  let k := Module.finrank ℝ (LinearMap.range P.toLin')
  change P.trace = (k : ℝ) at tr
  simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.of_apply, C, diag, mul_zero,
    if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at tr
  have tk : (2*(k : ℝ) - (N-1 : ℝ))*s = (N-1 : ℝ)*a-2*d := by
    rw [← mul_assoc, mul_comm (N : ℝ), mul_assoc] at tr
    have e := congrArg (fun x : ℝ => 2*s*x) tr
    rw [mul_inv_cancel_left₀ (by positivity : 2*s ≠ 0)] at e
    linear_combination -e - bn
  refine ⟨k, ?_⟩
  rw [← ss, ← mul_pow, tk]

private lemma nonregular (size : m = 8 ∨ m = 10) (r : ℤ) (hr : r = -1 ∨ r = 1)
    (reg : ∀ i, G.x p i = r) : False := by
  have hq : G.Q p = vN := by
    have e (i : V) : G.x p i ^ 2 = 1 := by rw [reg]; rcases hr with h|h <;> rw [h] <;> decide
    simp [Q,e]
  have hw (i) : G.w i = 0 := row0 (s := univ) (f := G.w) (fun j _ => G.w_nonneg j)
    (show G.W = 0 by rw [G.totalW,hq]; ring) (mem_univ i)
  have he (i j) : G.E i j = 0 := row0 (s := univ) (f := G.E i) (fun k _ => G.E_nonneg i k)
    (hw i) (mem_univ j)
  let d := p + r
  let u := (m : ℤ) + 4 + 2*r
  let a := 5 + 2*r
  have sq (i j : V) : ∑ k, (G.A i k : ℝ) * G.A k j =
      (u : ℝ) - a*G.A i j + (if i = j then (d : ℝ)-u else 0) := by
    have h := G.A2_eq p i j
    rw [reg, reg, (G.params).1, (G.params).2.1, (G.params).2.2.1, he] at h
    have h' : G.A2 i j = u - a*G.A i j + (if i = j then d-u else 0) := by
      unfold d u a
      rw [h]; split <;> ring
    unfold A2 at h'
    exact_mod_cast h'
  have row (i : V) : ∑ j, (G.A i j : ℝ) = d := by
    have h : G.deg i = d := by rw [G.dx,reg]
    unfold deg at h
    exact_mod_cast h
  have num : 0 < (a : ℝ)^2 + 4*(d-u : ℝ) ∧ (d : ℝ)^2 + a*d =
      (↑(4*m+13) : ℝ)*u + (d-u : ℝ) := by
    unfold a d u
    rcases size with h|h <;> rcases hr with e|e <;> norm_num [h,e]
  obtain ⟨k,hk⟩ := multiplicity (fun i j => (G.A i j : ℝ)) d a u (by positivity)
    num.1 (by simp [G.loopless]) (by intros i j; rw [G.symm]) row sq num.2
  have z : (2*(k : ℤ)-(vN-1))^2 * (a^2+4*(d-u)) = ((vN-1)*a-2*d)^2 := by
    push_cast at hk
    exact_mod_cast hk
  unfold d u a at z
  rcases size with h|h <;> rcases hr with e|e <;> norm_num [h,e] at z <;> omega

-- In the irregular case the degrees on X and Y are p - 1 and p.
-- The weight z is half the deficit on X and half the excess over two on Y.
private def X := univ.filter fun i => G.x p i = -1
private def Y := G.Xᶜ
private def h : ℤ := G.X.card
private def countA (i : V) (s : Finset V) := ∑ j ∈ s, G.A i j
private def D (i : V) (s : Finset V) := ∑ j ∈ s, G.E i j
private def z (i : V) := G.w i / 2 - 1 - G.x p i
private def Z (i : V) := ∑ j, G.A i j * G.z j
private def massZ := ∑ i, G.z i

private lemma splitXY (f : V → ℤ) : (∑ i ∈ G.X, f i) + ∑ i ∈ G.Y, f i = ∑ i, f i :=
  sum_add_sum_compl G.X f

private lemma sizes : (G.Y.card : ℤ) = vN - G.h := by
  have := G.splitXY (fun _ => 1)
  simp [h] at *
  omega

private lemma transposeSum (s t : Finset V) (f : V → V → ℤ) (hs : ∀ i j, f i j = f j i) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f j i := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hs i j

private lemma n0 (i : V) (s : Finset V) : 0 ≤ G.countA i s := sum_nonneg fun j _ => G.a0 i j
private lemma d0 (i : V) (s : Finset V) : 0 ≤ G.D i s := sum_nonneg fun j _ => G.E_nonneg i j
private lemma dLe (i : V) {s : Finset V} {j : V} (hj : j ∈ s) : G.E i j ≤ G.D i s :=
  single_le_sum (f := G.E i) (fun k _ => G.E_nonneg i k) hj
private lemma dW (i : V) (s : Finset V) : G.D i s ≤ G.w i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => G.E_nonneg i j)
private lemma nLe (i : V) (s : Finset V) : G.countA i s ≤ s.card := by
  have hb (j : V) (_ : j ∈ s) : G.A i j ≤ 1 := by rcases G.zero_one i j with a|a <;> omega
  simpa [countA] using sum_le_sum hb
private lemma nLt (i : V) {s : Finset V} (hi : i ∈ s) : G.countA i s < s.card := by
  have hb (j : V) (_ : j ∈ s) : G.A i j ≤ 1 := by rcases G.zero_one i j with a|a <;> omega
  simpa [countA] using sum_lt_sum hb ⟨i, hi, by rw [G.loopless]; decide⟩
private lemma xX {i : V} (hi : i ∈ G.X) : G.x p i = -1 := (mem_filter.mp hi).2
private lemma degX {i : V} (hi : i ∈ G.X) : G.deg i = p-1 := by
  have := G.xX hi; unfold x at *; omega
private lemma xy (i : V) : i ∈ G.X ∨ i ∈ G.Y := by simp [Y, or_not]
private lemma zw (i : V) : G.w i = 2 * G.z i + 2 + 2 * G.x p i := by
  have := G.evenW i
  unfold z; omega

private lemma xs (f : V → ℤ) (cx : ∀ i, G.x p i = -1 ∨ G.x p i = 0) :
    ∑ j, f j * G.x p j = -(∑ j ∈ G.X, f j) := by
  unfold X
  rw [sum_filter, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rcases cx j with e|e <;> simp [e]

private structure Classes (G : BookGraph (4*m+13) m (m+6)) : Prop where
  even : Even m
  size : m = 8 ∨ m = 10
  range : ∀ i, G.x p i = -1 ∨ G.x p i = 0
  nonreg : ∃ i, G.x p i = 0

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

private lemma xY {i : V} (hi : i ∈ G.Y) : G.x p i = 0 :=
  (C.range i).resolve_left fun e => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, e⟩)
private lemma degY {i : V} (hi : i ∈ G.Y) : G.deg i = p := by
  have := C.xY hi; unfold x at *; omega
private lemma z0 (i : V) : 0 ≤ G.z i := by
  have := G.zw i
  rcases C.range i with e|e
  · have := G.w_nonneg i; omega
  · have := G.floorZ C.even i e; omega

private lemma TH : G.T p = -G.h := by simpa [T, h] using G.xs (fun _ => 1) C.range
private lemma QH : G.Q p = G.h := by
  have he (i : V) : G.x p i ^ 2 = -G.x p i := by rcases C.range i with e|e <;> rw [e] <;> decide
  unfold Q; simp_rw [he, sum_neg_distrib]; change -G.T p = _; rw [C.TH, neg_neg]

private lemma hRange : 1 ≤ G.h ∧ G.h < vN ∧ G.h % 2 = 1 := by
  obtain ⟨i, hi⟩ := C.nonreg
  have hy : i ∈ G.Y := mem_compl.mpr (fun e => by have := G.xX e; omega)
  have := card_pos.mpr (show G.Y.Nonempty from ⟨_, hy⟩)
  have := G.sizes
  have := G.oddT
  have := C.TH
  have : 0 ≤ G.h := Int.natCast_nonneg _
  omega

private lemma mass : 2 * G.massZ = vN - G.h := by
  have hw : G.W = ∑ i, (2 * G.z i + 2 + 2 * G.x p i) := sum_congr rfl fun i _ => G.zw i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hw
  change G.W = 2 * G.massZ + ↑(4*m+13) * 2 + 2 * G.T p at hw
  rw [G.totalW, C.TH, C.QH] at hw
  omega

private lemma sX (i : V) : G.S p i = -G.countA i G.X := G.xs (G.A i) C.range

private lemma tx {i : V} (hi : i ∈ G.X) : 2 * G.countA i G.X = 2 * G.z i + G.h - 5 := by
  have hc := G.rowW i
  have hw := G.zw i
  rw [G.xX hi, C.sX, C.TH] at hc
  rw [G.xX hi] at hw
  linarith

private lemma ty {i : V} (hi : i ∈ G.Y) : 2 * G.countA i G.X = 2 * G.z i + G.h - 1 := by
  have hc := G.rowW i
  have hw := G.zw i
  rw [C.xY hi, C.sX, C.TH] at hc
  rw [C.xY hi] at hw
  linarith

private lemma balance (i : V) :
    4 * G.Z i + 4 * G.deg i + 4 * G.S p i =
    3*vN + 12 - vN * G.x p i - 9 * G.x p i ^ 2 - 2 * G.x p i ^ 3 -
    5 * G.h - 2 * G.S p i - (7 + 2 * G.x p i) * G.w i - 4 * G.D i G.X := by
  have hu : G.U p i = -G.S p i := by
    unfold U S; rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rcases C.range j with e|e <;> rw [e] <;> ring
  have hr : G.R p i = -G.D i G.X := G.xs (G.E i) C.range
  have e (j : V) : G.A i j * G.w j =
      2 * (G.A i j * G.z j) + 2 * G.A i j + 2 * (G.A i j * G.x p j) := by rw [G.zw]; ring
  have hw := G.aw i
  simp only [e, sum_add_distrib, ← mul_sum, C.TH, C.QH, hu, hr] at hw
  change 2 * (2 * G.Z i + 2 * G.deg i + 2 * G.S p i) = _ at hw
  linarith

private lemma zx {i : V} (hi : i ∈ G.X) : G.massZ - G.z i - G.Z i = G.D i G.X := by
  have hb := C.balance i
  rw [G.degX hi, G.zw, G.xX hi, C.sX] at hb
  linarith [C.mass, C.tx hi]

private lemma zy {i : V} (hi : i ∈ G.Y) :
    2 * G.Z i = 2*(m : ℤ) + 7 - G.h - 4 * G.z i - 2 * G.D i G.X := by
  have hb := C.balance i
  rw [C.degY hi, G.zw, C.xY hi, C.sX] at hb
  linarith [C.ty hi]

end Classes

private lemma sumA (i : V) : G.countA i G.X + G.countA i G.Y = G.deg i := G.splitXY (G.A i)
private lemma wx {i : V} (hi : i ∈ G.X) : G.w i = 2 * G.z i := by
  rw [G.zw, G.xX hi]; ring

private lemma const_sum (s : Finset V) (b : ℤ) : ∑ _ ∈ s, b = (s.card : ℤ) * b := by simp

private lemma zlow (i : V) (b : ℤ) (lo : ∀ j ∈ G.X, b ≤ G.z j) :
    b * G.countA i G.X ≤ ∑ j ∈ G.X, G.A i j * G.z j := by
  unfold countA
  rw [mul_sum]
  exact sum_le_sum fun j hj => by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (lo j hj) (G.a0 i j)

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

private lemma wy {i : V} (hi : i ∈ G.Y) : G.w i = 2 * G.z i + 2 := by rw [G.zw, C.xY hi]; ring

private lemma redZ {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.Y) (a : G.A i j = 1) :
    1 ≤ G.z i + G.z j := by
  have b := G.redBound j i (by rw [G.symm, a]) (by rw [C.xY hj, G.xX hi]; decide)
  rw [C.xY hj, G.xX hi, C.wy hj, G.wx hi] at b
  linarith

private lemma xpos (i : V) (hi : i ∈ G.X) : 1 ≤ G.z i := by
  have txi := C.tx hi
  have := G.n0 i G.X
  have := C.z0 i
  by_contra! h
  have hi0 : G.z i = 0 := by omega
  have hi5 : 5 ≤ G.h := by omega
  have lo (j : V) (hj : j ∈ G.Y) : G.A i j ≤ G.z j := by
    have := C.z0 j
    rcases G.zero_one i j with a|a
    · omega
    · have := C.redZ hi hj a; omega
  have hy : G.massZ ≤ ∑ j ∈ G.Y, G.z j := by
    have hb : G.countA i G.Y ≤ ∑ j ∈ G.Y, G.z j := sum_le_sum lo
    have := G.sumA i
    have := G.degX hi
    have := C.mass
    omega
  have hzx : ∑ j ∈ G.X, G.z j = 0 := by
    have hsplit : (∑ j ∈ G.X, G.z j) + ∑ j ∈ G.Y, G.z j = G.massZ := G.splitXY G.z
    have := sum_nonneg (s := G.X) (fun j _ => C.z0 j)
    omega
  have y1 (j : V) (hj : j ∈ G.Y) : (1 : ℤ) ≤ G.z j := by
    by_contra! he
    have h0 : G.countA j G.X = 0 := by
      apply sum_eq_zero
      intro k hk
      have := row0 (f := G.z) (fun l _ => C.z0 l) hzx hk
      rcases G.zero_one j k with a|a
      · exact a
      · have := C.redZ hk hj (by rw [G.symm, a]); omega
    have := C.ty hj
    have := C.z0 j
    omega
  have hs := sum_le_sum y1
  rw [const_sum, G.sizes] at hs
  have hsplit : (∑ j ∈ G.X, G.z j) + ∑ j ∈ G.Y, G.z j = G.massZ := G.splitXY G.z
  have := C.mass
  have := C.hRange
  omega

private lemma zlower (i : V) (b : ℤ) (lo : ∀ j ∈ G.X, b ≤ G.z j) : b * G.countA i G.X ≤ G.Z i := by
  unfold Z
  rw [← G.splitXY]
  exact (G.zlow i b lo).trans (le_add_of_nonneg_right
    (sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (C.z0 j)))

private lemma miss (i : V) {b : ℤ} (lo : ∀ j ∈ G.X, b ≤ G.z j)
    (hi : i ∈ G.X) :
    b*(G.h - 1 - G.countA i G.X) + (∑ j ∈ G.Y, (1-G.A i j)*G.z j) ≤ G.D i G.X := by
  have pt (j : V) (hj : j ∈ G.X) :
      b - b*G.A i j + (if i = j then G.z i - b else 0) ≤ G.z j - G.A i j * G.z j := by
    by_cases h : i = j
    · subst j; simp [G.loopless]
    rcases G.zero_one i j with a|a <;> simp [h, a, lo j hj]
  have hs := sum_le_sum pt
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq, hi, if_true, const_sum] at hs
  have hz := C.zx hi
  unfold massZ Z at hz
  rw [← G.splitXY, ← G.splitXY (fun j => G.A i j * G.z j)] at hz
  simp only [sub_mul, one_mul, sum_sub_distrib, h, countA]
  linarith only [hs,hz]

private lemma nonnegMiss (i j : V) : 0 ≤ (1-G.A i j)*G.z j :=
  mul_nonneg (by rcases G.zero_one i j with e|e <;> omega) (C.z0 j)

private lemma lowerX (i : V) (hi : i ∈ G.X) : G.h - 1 ≤ 2*G.z i := by
  obtain ⟨j,hj,lo⟩ := exists_min_image G.X G.z ⟨i,hi⟩
  have a := C.miss j lo hj
  have b := sum_nonneg (s := G.Y) (fun k _ => C.nonnegMiss j k)
  have c := G.dW j G.X
  rw [G.wx hj] at c
  have e : G.h - 1 - G.countA j G.X ≤ 2 := by
    by_contra! e
    nlinarith only [a,b,c,mul_pos (show 0 < G.z j from C.xpos j hj) (sub_pos.mpr e)]
  have := C.tx hj
  have := lo i hi
  omega

private lemma upperX (i : V) (hi : i ∈ G.X) : 2*G.z i ≤ G.h + 3 := by
  have h : G.countA i G.X < G.h := G.nLt i hi
  have := C.tx hi
  omega

private lemma upperY {i : V} (hi : i ∈ G.Y) (b : ℤ) (lo : ∀ j ∈ G.X, b ≤ G.z j) :
    b*(2*G.z i + G.h - 1) + 4*G.z i + 2*G.D i G.X ≤ 2*(m : ℤ)+7-G.h := by
  rw [← C.ty hi]
  linarith only [C.zlower i b lo,C.zy hi]

private lemma small : G.h = 3 ∨ G.h = 5 ∨ (G.h = 7 ∧ m = 10) := by
  have hr := C.hRange
  have lb := C.size
  by_cases h : G.h = 1
  · exact (even_gap6_a1_impossible C.even (by omega) G C.range
      (show G.X.card = 1 by unfold BookGraph.h at h; omega)).elim
  by_cases e : 7 ≤ G.h
  · have a := sum_le_sum (s := G.X) (f := fun _ => (3 : ℤ)) (g := G.z)
      (fun i hi => by have := C.lowerX i hi; omega)
    rw [const_sum] at a
    change G.h * 3 ≤ _ at a
    have := sum_nonneg (s := G.Y) (fun i _ => C.z0 i)
    have hs : (∑ i ∈ G.X, G.z i) + ∑ j ∈ G.Y, G.z j = G.massZ := G.splitXY G.z
    have := C.mass
    omega
  omega

private lemma normNbr {i : V} (hi : i ∈ G.X) (h : G.h ≤ 7) :
    ∃ j ∈ G.Y, G.A i j = 1 := by
  have ha := G.sumA i
  have hb : G.countA i G.X ≤ G.h := G.nLe i _
  have := G.degX hi
  have := C.size
  obtain ⟨j,hj,a⟩ := exists_ne_zero_of_sum_ne_zero (show G.countA i G.Y ≠ 0 by omega)
  exact ⟨j,hj,(G.zero_one i j).resolve_left a⟩

private lemma weightedTerm (i : V) {j : V} (hj : j ∈ G.X)
    {b : ℤ} (lo : ∀ k ∈ G.X, b ≤ G.z k) :
    G.A i j * (G.z j - b) ≤ G.Z i - b*G.countA i G.X := by
  have ht := single_le_sum (s := G.X) (f := fun k => G.A i k*(G.z k-b))
    (fun k hk => mul_nonneg (G.a0 i k) (sub_nonneg.mpr (lo k hk))) hj
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at ht
  have hn := sum_nonneg (s := G.Y) (fun k _ => mul_nonneg (G.a0 i k) (C.z0 k))
  unfold Z countA
  rw [← G.splitXY]
  linarith only [ht,hn]

omit C in
private lemma pairX {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.X) (ne : i ≠ j) :
    G.A2 i j = (m : ℤ)+2 - 3*G.A i j - G.E i j := by
  rw [G.A2_eq p, G.xX hi, G.xX hj, (G.params).1, (G.params).2.1, if_neg ne]
  ring

private lemma pairY {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.Y) :
    G.A2 i j = (m : ℤ)+3 - 4*G.A i j - G.E i j := by
  have ne : i ≠ j := fun e => (mem_compl.mp hj) (e ▸ hi)
  rw [G.A2_eq p, G.xX hi, C.xY hj, (G.params).1, (G.params).2.1, if_neg ne]
  ring

private lemma comm {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.Y) :
    ∑ k, G.A i k * G.E j k = (∑ k, G.E i k * G.A j k) +
      G.z j - G.z i + 3*G.A i j + G.E i j := by
  have h := G.commutator_eq p i j
  rw [sum_sub_distrib, G.xX hi, C.xY hj, C.sX, C.sX, C.pairY hi hj, (G.params).2.2.1] at h
  simp_rw [fun k => G.E_symm k j, fun k => G.symm k j] at h
  rw [G.symm j i, G.E_symm j i] at h
  linarith only [h, C.tx hi, C.ty hj]

private lemma capacity {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.Y) :
    (∑ k ∈ G.X, G.E i k * G.A j k) + (∑ k ∈ G.Y, G.E i k * G.A j k) +
      2*G.E i j + 3*G.A i j ≤ 2 + G.z i + G.z j := by
  have pt (k : V) (_ : k ∈ univ) :
      G.A i k * G.E j k + (if i = k then G.E i j else 0) ≤ G.E j k := by
    by_cases e : i = k
    · subst k; simp [G.loopless, G.E_symm j i]
    rcases G.zero_one i k with a|a <;> simp [e,a,G.E_nonneg]
  have hs := sum_le_sum pt
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _), C.comm hi hj, ← G.splitXY] at hs
  change _ ≤ G.w j at hs
  linarith only [hs,C.wy hj]

private lemma capX {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.Y) :
    (∑ k ∈ G.X, G.E i k * G.A j k) + 3*G.A i j ≤ 2 + G.z i + G.z j := by
  have hn := sum_nonneg (s := G.Y) (fun k _ => mul_nonneg (G.E_nonneg i k) (G.a0 j k))
  linarith only [hn,C.capacity hi hj,G.E_nonneg i j]

omit C in
private lemma sumZ :
    (∑ i ∈ G.X, G.z i) + ∑ i ∈ G.Y, G.z i = G.massZ := G.splitXY G.z

end Classes

private lemma sumD (i : V) : G.D i G.X + G.D i G.Y = G.w i := G.splitXY (G.E i)

private lemma swap (s t : Finset V) (f : V → ℤ) :
    ∑ i ∈ s, ∑ j ∈ t, G.A i j * f j = ∑ j ∈ t, G.countA j s * f j := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    rw [countA, sum_mul]
    exact sum_congr rfl fun i _ => by rw [G.symm]

private lemma csplit (s : Finset V) (f : V → ℤ) (e : s ⊆ G.X) :
    ∑ j ∈ s, f j + ∑ j ∈ G.X \ s, f j = ∑ j ∈ G.X, f j := by rw [add_comm,sum_sdiff e]

private lemma a1 (i j : V) : G.A i j ≤ 1 := by rcases G.zero_one i j with h|h <;> omega

private lemma full {i : V} {s : Finset V} (h : G.countA i s = s.card) {j : V} (hj : j ∈ s) :
    G.A i j = 1 := eqrow (f := G.A i) (g := fun _ => 1) (fun k _ => G.a1 i k)
      (by rw [const_sum,mul_one]; exact h.ge) hj

private lemma tightX {i : V} (hi : i ∈ G.X) (h : G.countA i G.X + 1 = G.h)
    {j : V} (hj : j ∈ G.X) (ne : i ≠ j) : G.A i j = 1 := by
  have a (k : V) (_ : k ∈ G.X) : G.A i k + (if i = k then 1 else 0) ≤ 1 := by
    by_cases e : i = k
    · subst k; simp [G.loopless]
    simpa [e] using G.a1 i k
  have hs : ∑ _ ∈ G.X, (1 : ℤ) ≤ ∑ k ∈ G.X, (G.A i k + if i = k then 1 else 0) := by
    rw [sum_add_distrib, sum_ite_eq, if_pos hi, const_sum,mul_one]
    exact h.ge
  simpa [ne] using eqrow a hs hj

private lemma A2split (i j : V) :
    (∑ k ∈ G.X, G.A i k * G.A j k) + (∑ k ∈ G.Y, G.A i k * G.A j k) = G.A2 i j := by
  rw [G.splitXY]
  exact sum_congr rfl fun k _ => by rw [G.symm j k]

private lemma commonUpper (i j : V) (s : Finset V) :
    (∑ k ∈ s, G.A i k * G.A j k) ≤ G.countA i s - (if j ∈ s then G.A i j else 0) := by
  have pt (k : V) (_ : k ∈ s) :
      G.A i k * G.A j k ≤ G.A i k - (if j = k then G.A i j else 0) := by
    by_cases e : j = k
    · subst k; simp [G.loopless]
    rw [if_neg e,sub_zero]
    exact mul_le_of_le_one_right (G.a0 i k) (G.a1 j k)
  simpa only [countA,sum_sub_distrib,sum_ite_eq] using sum_le_sum pt

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

-- Equality at a vertex missing two other low vertices fixes all its nonneighbors.
private lemma saturated {i : V} (hi : i ∈ G.X) (h : 2*G.z i = G.h - 1) :
    G.D i G.X = 2*G.z i ∧ G.D i G.Y = 0 ∧
    (∀ j ∈ G.X, G.A i j = 0 → G.z j = G.z i) ∧
    (∀ j ∈ G.Y, 0 < G.z j → G.A i j = 1) := by
  have a (j : V) (hj : j ∈ G.X) : G.z i - G.A i j * G.z i ≤ G.z j - G.A i j * G.z j := by
    have := C.lowerX j hj
    rcases G.zero_one i j with e|e <;> rw [e] <;> omega
  have b (j : V) (_ : j ∈ G.Y) : 0 ≤ G.z j - G.A i j * G.z j := by
    rcases G.zero_one i j with e|e <;> simp [e,C.z0]
  have u : ∑ j ∈ G.X, (G.z i - G.A i j * G.z i) = 3*G.z i := by
    rw [sum_sub_distrib, ← sum_mul, const_sum]
    change G.h * _ - G.countA i G.X * _ = _
    have e : G.h - G.countA i G.X = 3 := by have := C.tx hi; omega
    rw [← sub_mul,e]
  have v := G.splitXY (fun j => G.z j - G.A i j * G.z j)
  rw [sum_sub_distrib (s := univ)] at v
  change _ = G.massZ - G.Z i at v
  have s := sum_le_sum a
  have t := sum_nonneg b
  have := C.zx hi
  have := G.sumD i
  have := G.d0 i G.Y
  have := G.wx hi
  refine ⟨by omega,by omega,?_,?_⟩
  · intro j hj e
    have := eqrow a (by omega) hj
    rw [e] at this; omega
  · intro j hj e
    have hb := row0 b (by omega) hj
    rcases G.zero_one i j with f|f <;> rw [f] at hb <;> omega

private lemma aggregate {j : V} (hj : j ∈ G.Y) (b : ℤ) (cap : ∀ i, G.countA i G.X ≤ b) :
    (∑ k ∈ G.X, G.A j k * G.D k G.X) + (∑ k ∈ G.Y, G.A j k * G.D k G.X) +
    G.h*G.z j - (∑ i ∈ G.X, G.z i) + 3*G.countA j G.X + G.D j G.X ≤ b*G.w j := by
  have e := sum_congr (s₁ := G.X) rfl (fun i hi => C.comm hi hj)
  have l : ∑ i ∈ G.X, ∑ k, G.A i k * G.E j k ≤ b*G.w j := by
    rw [G.swap,w,mul_sum]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (cap k) (G.E_nonneg j k)
  have r : ∑ i ∈ G.X, ∑ k, G.E i k * G.A j k = ∑ k, G.A j k * G.D k G.X := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => by
      rw [D,mul_sum]
      exact sum_congr rfl fun i _ => by rw [G.E_symm,mul_comm]
  rw [e, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_add_distrib, r,
    ← G.splitXY, const_sum, ← mul_sum] at l
  simp_rw [fun i => G.symm i j, fun i => G.E_symm i j] at l
  exact l

private lemma seven (h : G.h = 7) (hm : m = 10) : False := by
  have lo (i : V) (hi : i ∈ G.X) : 3 ≤ G.z i := by have := C.lowerX i hi; omega
  have yz (j : V) (hj : j ∈ G.Y) : G.z j = 0 := by
    have := C.upperY hj 3 lo
    have := C.z0 j
    have := G.d0 j G.X
    omega
  have cap (j : V) (hj : j ∈ G.Y) : G.Z j - 3*G.countA j G.X ≤ 1 := by
    have := C.zy hj
    have := C.ty hj
    have := G.d0 j G.X
    have := yz j hj
    omega
  have up (i : V) (hi : i ∈ G.X) : G.z i ≤ 4 := by
    obtain ⟨j,hj,a⟩ := C.normNbr hi h.le
    have e := C.weightedTerm j hi lo
    rw [G.symm j i,a] at e
    have := cap j hj
    omega
  have total : ∑ i ∈ G.X, (G.z i - 3) = 2 := by
    have hs := sumZ (G := G)
    rw [sum_eq_zero yz] at hs
    rw [sum_sub_distrib,const_sum]
    change _ - G.h * 3 = _
    have := C.mass
    omega
  obtain ⟨i,hi,zi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ G.X, (G.z i - 3) ≠ 0 by omega)
  have ei : G.z i = 4 := by have := up i hi; have := lo i hi; omega
  have left := add_sum_erase G.X (fun k => G.z k - 3) hi
  obtain ⟨j,hj',zj⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ k ∈ G.X.erase i, (G.z k - 3) ≠ 0 by omega)
  obtain ⟨ne,hj⟩ := mem_erase.mp hj'
  have ej : G.z j = 4 := by have := up j hj; have := lo j hj; omega
  have off (k : V) (hk : k ∈ G.Y) : G.A i k * G.A j k = 0 := by
    have b := two_terms (s := G.X) (f := fun l => G.A k l*(G.z l-3))
      (fun l hl => mul_nonneg (G.a0 k l) (sub_nonneg.mpr (lo l hl))) hi hj ne.symm
    rw [ei,ej,G.symm k i,G.symm k j] at b
    simp only [mul_sub,sum_sub_distrib,← sum_mul] at b
    have d := sum_nonneg (s := G.Y) (fun l _ => mul_nonneg (G.a0 k l) (C.z0 l))
    have f := cap k hk
    unfold countA Z at f
    rw [← G.splitXY] at f
    rcases G.zero_one i k with a|a <;> rcases G.zero_one j k with e|e <;>
      rw [a,e] at b ⊢ <;> norm_num at b ⊢
    linarith only [b,d,f]
  have dh : G.D i G.X ≤ 4 := by
    have pt (k : V) (hk : k ∈ G.X) : G.z k - G.A i k*G.z k ≤ 4 - 4*G.A i k := by
      rcases G.zero_one i k with a|a <;> rw [a] <;> have := up k hk <;> omega
    have hs := sum_le_sum pt
    rw [sum_sub_distrib,sum_sub_distrib,const_sum,← mul_sum] at hs
    change _ ≤ G.h * 4 - 4 * G.countA i G.X at hs
    have t := sumZ (G := G)
    rw [sum_eq_zero yz] at t
    have z := C.zx hi
    rw [Z,← G.splitXY,sum_eq_zero (s := G.Y) (fun k hk => by rw [yz k hk,mul_zero])] at z
    have := C.tx hi
    omega
  have e := G.A2split i j
  rw [sum_eq_zero off,pairX hi hj ne.symm] at e
  have b := G.commonUpper i j G.X
  rw [if_pos hj] at b
  have := G.dLe i hj
  have := C.tx hi
  have := G.a1 i j
  omega

end Classes

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

private lemma triBound (h : G.h = 3) {j : V} (hj : j ∈ G.Y) : G.z j ≤ 2 := by
  have b : G.countA j G.X ≤ G.h := G.nLe j _
  have := C.ty hj
  omega

private lemma triAll (h : G.h = 3) {j : V} (hj : j ∈ G.Y) (z : G.z j = 2)
    {i : V} (hi : i ∈ G.X) : G.A j i = 1 :=
  G.full (s := G.X) (by change _ = G.h; have := C.ty hj; omega) hi

private lemma emptyThree (h : G.h = 3) {i : V} (hi : i ∈ G.X) (zi : G.z i = 1) : False := by
  have low (j : V) (hj : j ∈ G.X) : G.z j = 1 := by
    have a : G.A i j = 0 := by
      have q := C.tx hi
      have b := single_le_sum (f := G.A i) (fun k _ => G.a0 i k) hj
      change _ ≤ G.countA i G.X at b
      have := G.a0 i j
      omega
    exact ((C.saturated hi (by omega)).2.2.1 j hj a).trans zi
  have dz (j : V) (hj : j ∈ G.Y) : G.D j G.X = 0 := by
    apply sum_eq_zero
    intro k hk
    have e := (C.saturated hk (by rw [low k hk]; omega)).2.1
    rw [G.E_symm]
    exact row0 (s := G.Y) (f := G.E k) (fun l _ => G.E_nonneg k l) e hj
  have even (j : V) (hj : j ∈ G.Y) : G.z j = 2*(G.z j/2) := by
    have a := C.triBound h hj
    have := C.z0 j
    by_cases q : 0 < G.z j
    · have b : G.countA j G.X = G.h := by
        have r (k : V) (hk : k ∈ G.X) : G.A j k = 1 := by
          rw [G.symm]; exact (C.saturated hk (by rw [low k hk]; omega)).2.2.2 j hj q
        rw [countA,sum_congr rfl r,const_sum,mul_one]; rfl
      have := C.ty hj
      omega
    omega
  obtain ⟨j,hj,z⟩ : ∃ j ∈ G.Y, G.z j = 0 := by
    by_contra! e
    have a := sum_le_sum (s := G.Y) (f := fun _ => (1 : ℤ)) (g := G.z)
      (fun j hj => by have := e j hj; have := C.z0 j; omega)
    rw [const_sum,G.sizes] at a
    have := sum_nonneg (s := G.X) (fun k _ => C.z0 k)
    have := sumZ (G := G)
    have := C.mass
    omega
  have e := C.zy hj
  have a : ∑ k ∈ G.X, G.A j k * G.z k = G.countA j G.X :=
    sum_congr rfl fun k hk => by rw [low k hk,mul_one]
  have b : ∑ k ∈ G.Y, G.A j k * G.z k = 2*∑ k ∈ G.Y, G.A j k * (G.z k/2) := by
    rw [mul_sum]
    exact sum_congr rfl fun k hk => by linear_combination G.A j k * even k hk
  rw [Z, ← G.splitXY,a,b,dz j hj] at e
  have := C.ty hj
  have := C.size
  omega

private lemma missedMass {i : V} (hi : i ∈ G.X) :
    (∑ j ∈ G.Y, (1-G.A i j)*G.z j) =
    G.D i G.X + G.z i + (∑ j ∈ G.X, G.A i j * G.z j) - ∑ j ∈ G.X, G.z j := by
  have a := C.zx hi
  rw [Z,← G.splitXY] at a
  simp only [sub_mul,one_mul,sum_sub_distrib]
  linarith only [a,sumZ (G := G)]

private lemma completeThree (h : G.h = 3) (lo : ∀ i ∈ G.X, G.z i = 3) : False := by
  have nx (i : V) (hi : i ∈ G.X) : G.countA i G.X = 2 := by
    have := C.tx hi; rw [lo i hi] at this; omega
  have sx : ∑ i ∈ G.X, G.z i = 9 := by
    rw [sum_congr rfl lo,const_sum]; change G.h * 3 = _; omega
  have sy : ∑ j ∈ G.Y, G.z j = 2*(m : ℤ) - 4 := by
    have := sumZ (G := G); have := C.mass; omega
  have zy (j : V) (hj : j ∈ G.Y) : G.z j = 0 ∨ G.z j = 1 := by
    have a := C.upperY hj 3 (fun i hi => (lo i hi).ge)
    have := C.size; have := G.d0 j G.X; have := C.z0 j
    omega
  have cap (j : V) : G.countA j G.X ≤ 2 := by
    rcases G.xy j with e|e
    · exact (nx j e).le
    have := zy j e; have := C.ty e; omega
  have miss (i : V) (hi : i ∈ G.X) : (∑ j ∈ G.Y, (1-G.A i j)*G.z j) = G.D i G.X := by
    have q : ∑ j ∈ G.X, G.A i j * G.z j = G.countA i G.X * 3 := by
      rw [countA,sum_mul]; exact sum_congr rfl fun j hj => by rw [lo j hj]
    rw [C.missedMass hi,q,lo i hi,nx i hi,sx]; ring
  have sd : ∑ i ∈ G.X, G.D i G.X = 2*(m : ℤ) - 4 := by
    simp_rw [← sum_congr rfl miss]
    simp only [sub_mul, one_mul,sum_sub_distrib]
    rw [const_sum,G.swap]
    have q (j : V) (hj : j ∈ G.Y) : G.countA j G.X * G.z j = 2*G.z j := by
      have t := C.ty hj
      rcases zy j hj with a|a <;> rw [a] at t ⊢ <;> linarith only [t,h]
    rw [sum_congr rfl q, ← mul_sum,sy]
    change G.h * _ - _ = _
    rw [h]; ring
  have single (i : V) (hi : i ∈ G.X) : ∃ y ∈ G.Y, G.A i y = 1 ∧ G.z y = 0 := by
    by_contra! e
    have a : G.countA i G.Y ≤ ∑ j ∈ G.Y, G.z j := by
      apply sum_le_sum
      intro j hj
      have := zy j hj; have := e j hj
      rcases G.zero_one i j with u|u <;> omega
    have := G.sumA i; have := G.degX hi; have := nx i hi
    omega
  have pos (i : V) (hi : i ∈ G.X) : 0 < G.D i G.X := by
    obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp (show G.X.card = 3 by unfold BookGraph.h at h; omega)
    have bound (j k : V) (hj : j ∈ G.X) (hk : k ∈ G.X) : G.E j k ≤ 5 := by
      obtain ⟨y,hy,ay,yz⟩ := single k hk
      have r := C.capX hj hy
      have f := single_le_sum (s := G.X) (f := fun l => G.E j l * G.A y l)
        (fun l _ => mul_nonneg (G.E_nonneg j l) (G.a0 y l)) hk
      rw [G.symm y k,ay] at f
      have := G.a0 j y
      rw [lo j hj] at r
      omega
    have ha : a ∈ G.X := by simp [e]
    have hb : b ∈ G.X := by simp [e]
    have hc : c ∈ G.X := by simp [e]
    have s := sd
    have l := G.d0 i G.X
    have := bound a b ha hb; have := bound a c ha hc; have := bound b c hb hc
    have := G.E_nonneg a b; have := G.E_nonneg a c; have := G.E_nonneg b c
    have := C.size
    rw [e] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with f|f|f <;> rw [f] <;>
      simp [D,e,ab,ac,bc,G.ed,G.E_symm b a,G.E_symm c a,G.E_symm c b] at s ⊢ <;> omega
  have lb (i : V) (hi : i ∈ G.X) : 2*(m : ℤ) - 12 ≤ G.D i G.X := by
    obtain ⟨j,hj,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j ∈ G.Y, (1-G.A i j)*G.z j ≠ 0
      by rw [miss i hi]; exact (pos i hi).ne')
    have zj : G.z j = 1 := by rcases zy j hj with a|a <;> simp [a] at nz ⊢
    have aj : G.A j i = 0 := by rw [G.symm]; rcases G.zero_one i j with a|a <;> simp [a] at nz ⊢
    have nxj : G.countA j G.X = 2 := by have := C.ty hj; omega
    have eq (k : V) (hk : k ∈ G.X) : 1 - G.A j k = if i = k then 1 else 0 := by
      have r (l : V) (_ : l ∈ G.X) : (if i = l then (1 : ℤ) else 0) ≤ 1 - G.A j l := by
        by_cases f : i = l
        · subst l; simp [aj]
        simp [f,G.a1]
      symm
      apply eqrow r _ hk
      rw [sum_ite_eq,if_pos hi,sum_sub_distrib,const_sum]
      change G.h * 1 - G.countA j G.X ≤ _
      omega
    have s : ∑ k ∈ G.X, G.A j k * G.D k G.X = (∑ k ∈ G.X, G.D k G.X) - G.D i G.X := by
      have r (k : V) (hk : k ∈ G.X) :
          G.A j k * G.D k G.X = G.D k G.X - (if i = k then G.D i G.X else 0) := by
        by_cases u : i = k
        · subst k; simp [aj]
        have := eq k hk; rw [if_neg u] at this
        rw [if_neg u,show G.A j k = 1 by omega]; ring
      rw [sum_congr rfl r,sum_sub_distrib,sum_ite_eq,if_pos hi]
    have q := C.aggregate hj 2 cap
    rw [s,sd,h,zj,sx,nxj,C.wy hj,zj] at q
    have := sum_nonneg (s := G.Y) (fun k _ => mul_nonneg (G.a0 j k) (G.d0 k G.X))
    have := G.d0 j G.X
    omega
  have l := sum_le_sum lb
  rw [const_sum,sd] at l
  change G.h * _ ≤ _ at l
  rw [h] at l
  have hm : m = 8 := by have := C.size; omega
  have dx (i : V) (hi : i ∈ G.X) : G.D i G.X = 4 := by
    have q := eqrow lb (by rw [const_sum,sd]; change _ ≤ G.h * _; rw [h]; omega) hi
    omega
  have zero (j : V) (hj : j ∈ G.Y) (zj : G.z j = 1) :
      G.D j G.X = 0 ∧ ∀ k ∈ G.Y, G.A j k = 1 → G.D k G.X = 0 := by
    have q := C.aggregate hj 2 cap
    have r (i : V) (hi : i ∈ G.X) : G.A j i*G.D i G.X = G.A j i * 4 := by rw [dx i hi]
    rw [sum_congr rfl r, ← sum_mul,h,zj,sx,C.wy hj,zj] at q
    have t := C.ty hj
    unfold countA at t q
    have nn (k : V) (_ : k ∈ G.Y) := mul_nonneg (G.a0 j k) (G.d0 k G.X)
    have := sum_nonneg nn
    have := G.d0 j G.X
    refine ⟨by omega,?_⟩
    intro k hk a
    have := row0 nn (by omega) hk
    simpa [a] using this
  have all (j : V) (hj : j ∈ G.Y) : G.D j G.X = 0 := by
    by_contra e
    have zj : G.z j = 0 := (zy j hj).resolve_right (fun u => e (zero j hj u).1)
    have r (k : V) (hk : k ∈ G.Y) : G.A j k * G.z k = 0 := by
      rcases zy k hk with u|u
      · simp [u]
      rcases G.zero_one j k with f|f
      · simp [f]
      exact (e ((zero k hk u).2 j hj (by rw [G.symm,f]))).elim
    have a (k : V) (hk : k ∈ G.X) : G.A j k * G.z k = G.A j k*3 := by rw [lo k hk]
    have v := C.zy hj
    rw [Z, ← G.splitXY, sum_eq_zero r, sum_congr rfl a, ← sum_mul] at v
    have t := C.ty hj
    unfold countA at t
    have := G.dW j G.X
    have := C.wy hj
    omega
  have ex (i : V) (hi : i ∈ G.X) : G.D i G.Y = 2 := by
    have := G.sumD i; have := dx i hi; have := G.wx hi; have := lo i hi; omega
  have r : ∑ i ∈ G.X, G.D i G.Y = ∑ j ∈ G.Y, G.D j G.X := transposeSum _ _ G.E G.E_symm
  rw [sum_congr rfl ex,const_sum,sum_eq_zero all] at r
  change G.h * 2 = _ at r
  omega

end Classes

-- For a low path, a,b,c are its three pair deficits. The normal vertex
-- has incidence vector (x,y,z) and deficits (r,s,t) toward the path.
private lemma noColumn (a b c x y z r s t : ℤ)
    (pa : 0 ≤ a) (_pb : 0 ≤ b) (pc : 0 ≤ c)
    (qa : 2 ≤ a+c ∧ a+c ≤ 3) (qb : 2 ≤ b+c ∧ b+c ≤ 3)
    (qc : a+b ≤ 4) (q : a+b+c ≤ 4)
    (bx : x = 0 ∨ x = 1) (by' : y = 0 ∨ y = 1) (bz : z = 0 ∨ z = 1)
    (sr : 0 ≤ r) (ss : 0 ≤ s) (st : 0 ≤ t)
    (withE : r+s+t ≤ 2*(x+y+z)) (low : 1 ≤ x+y+z)
    (double : x+y+z = 2 → (x = 0 → 1 ≤ a+b) ∧ (y = 0 → 3 ≤ a+c) ∧ (z = 0 → 3 ≤ b+c))
    (cap0 : a*y+b*z+2*r+3*x ≤ 4+x+y+z)
    (cap1 : a*x+c*z+2*s+t+3*y ≤ 3+x+y+z)
    (cap2 : b*x+c*y+2*t+s+3*z ≤ 3+x+y+z)
    (balance : (1-y)*r+x*s ≤ 5-a-b-c)
    (avoid : ((a+c = 3 ∧ 0 < s) ∨ (a+b = 4 ∧ 0 < r)) →
      x+y+z ≤ 2 ∧ 13-4*x-3*y-3*z-(r+s+t) ≤ 2*(a+b+c)-4) :
    (a+c = 3 → s = 0) ∧ (a+b = 4 → r = 0) ∧
    (a = 1 → b = 1 → c = 1 → y*s = 0) := by
  rcases bx with h|h <;> rcases by' with k|k <;> rcases bz with l|l <;>
    subst x <;> subst y <;> subst z <;> norm_num at * <;> omega

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

private lemma strongCap {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.Y) :
    (∑ k ∈ G.X, G.E i k * G.A j k) + G.E i j + 3*G.A i j +
      (∑ k ∈ G.X, (1-G.A i k) * G.E j k) ≤ 2 + G.z i + G.z j := by
  have a := C.comm hi hj
  rw [← G.splitXY, ← G.splitXY (fun k => G.E i k * G.A j k)] at a
  have b : ∑ k ∈ G.Y, G.A i k * G.E j k ≤ G.D j G.Y :=
    sum_le_sum fun k _ => mul_le_of_le_one_left (G.E_nonneg j k) (G.a1 i k)
  have nn := sum_nonneg (s := G.Y) (fun k _ => mul_nonneg (G.E_nonneg i k) (G.a0 j k))
  simp only [sub_mul,one_mul,sum_sub_distrib]
  have d := G.sumD j
  unfold D at d b
  linarith only [a,b,d,nn,C.wy hj]

private lemma endpoint {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.Y) (h : G.h = 3)
    (zj : G.z j = 2) (di : G.D i G.X = 1 + G.z i) :
    G.E i j = 0 ∧ (∀ y ∈ G.Y, G.E i y ≠ 0 → G.A j y = 0) ∧
      ∀ k, G.E j k ≠ 0 → G.A i k = 1 := by
  have e := C.comm hi hj
  have f : ∑ k ∈ G.X, G.E i k * G.A j k = G.D i G.X :=
    sum_congr rfl fun k hk => by rw [C.triAll h hj zj hk,mul_one]
  rw [← G.splitXY (fun k => G.E i k * G.A j k), f, G.symm i j, C.triAll h hj zj hi] at e
  have ub (k : V) (_ : k ∈ univ) := mul_le_of_le_one_left (G.E_nonneg j k) (G.a1 i k)
  have u := sum_le_sum ub
  change _ ≤ G.w j at u
  have v (k : V) (_ : k ∈ G.Y) := mul_nonneg (G.E_nonneg i k) (G.a0 j k)
  have := sum_nonneg v
  have := C.wy hj
  have := G.E_nonneg i j
  refine ⟨by omega,?_,?_⟩
  · intro y hy n
    exact (mul_eq_zero.mp (row0 v (by omega) hy)).resolve_left n
  · intro k n
    have r := eqrow ub (by change G.w j ≤ _; omega) (mem_univ k)
    rcases G.zero_one i k with a|a
    · rw [a,zero_mul] at r; exact (n r.symm).elim
    · exact a

set_option maxHeartbeats 2400000 in
private lemma pathThree (h : G.h = 3) (i j k : V) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hx : G.X = {i,j,k}) (aij : G.A i j = 1) (aik : G.A i k = 1) (ajk : G.A j k = 0)
    (ord : G.E i k ≤ G.E i j) : False := by
  have hi : i ∈ G.X := by simp [hx]
  have hj : j ∈ G.X := by simp [hx]
  have hk : k ∈ G.X := by simp [hx]
  have zi : G.z i = 3 := by
    have t := C.tx hi; simp [countA,hx,ij,ik,jk,G.loopless,aij,aik] at t; omega
  have zj : G.z j = 2 := by
    have t := C.tx hj; simp [countA,hx,ij,ik,jk,G.loopless,ajk,G.symm j i,aij] at t; omega
  have zk : G.z k = 2 := by
    have t := C.tx hk; simp [countA,hx,ij,ik,jk,G.loopless,G.symm k j,G.symm k i,aik,ajk] at t; omega
  have sx : ∑ u ∈ G.X, G.z u = 7 := by simp [hx,ij,ik,jk,zi,zj,zk]
  have sy : ∑ u ∈ G.Y, G.z u = 2*(m : ℤ) - 2 := by
    have := sumZ (G := G); have := C.mass; omega
  have di : G.D i G.X = G.E i j + G.E i k := by simp [D,hx,ij,ik,jk,G.ed]
  have dj : G.D j G.X = G.E i j + G.E j k := by simp [D,hx,ij,ik,jk,G.ed,G.E_symm j i]
  have dk : G.D k G.X = G.E i k + G.E j k := by simp [D,hx,ij,ik,jk,G.ed,G.E_symm k i,G.E_symm k j]
  have mi : (∑ y ∈ G.Y, (1-G.A i y)*G.z y) = G.D i G.X := by
    rw [C.missedMass hi,sx]; simp [hx,ij,ik,jk,zi,zj,zk,G.loopless,aij,aik]; ring
  have mj : (∑ y ∈ G.Y, (1-G.A j y)*G.z y) = G.D j G.X - 2 := by
    rw [C.missedMass hj,sx]; simp [hx,ij,ik,jk,zi,zj,zk,G.loopless,G.symm j i,aij,ajk]; ring
  have mk : (∑ y ∈ G.Y, (1-G.A k y)*G.z y) = G.D k G.X - 2 := by
    rw [C.missedMass hk,sx]; simp [hx,ij,ik,jk,zi,zj,zk,G.loopless,G.symm k i,G.symm k j,aik,ajk]; ring
  have cnt (y : V) (hy : y ∈ G.Y) : G.A i y + G.A j y + G.A k y = G.z y + 1 := by
    have t := C.ty hy
    simp [countA,hx,ij,ik,jk,G.symm y i,G.symm y j,G.symm y k] at t
    omega
  have nr (y : V) (hy : y ∈ G.Y) :
      ∑ u ∈ G.Y, G.A y u * G.z u = (m : ℤ)+2 - 2*G.z y - 3*G.A i y -
        2*G.A j y - 2*G.A k y - G.D y G.X := by
    have a := C.zy hy
    rw [Z,← G.splitXY] at a
    have b : ∑ u ∈ G.X, G.A y u * G.z u = 3*G.A i y + 2*G.A j y + 2*G.A k y := by
      simp [hx,ij,ik,jk,zi,zj,zk,G.symm y i,G.symm y j,G.symm y k]; ring
    rw [b] at a
    omega
  let d := fun y => (1-G.A i y)*G.z y + (1-G.A j y)*G.z y + (1-G.A k y)*G.z y
  have ds : ∑ y ∈ G.Y, d y = 2*(G.E i j+G.E i k+G.E j k)-4 := by
    simp only [d,sum_add_distrib,mi,mj,mk,di,dj,dk]; ring
  have dv (y : V) (hy : y ∈ G.Y) : d y = (2-G.z y)*G.z y := by
    unfold d
    linear_combination -G.z y * cnt y hy
  have p1 := sum_nonneg (s := G.Y) (fun y _ => C.nonnegMiss j y)
  have p2 := sum_nonneg (s := G.Y) (fun y _ => C.nonnegMiss k y)
  have q1 := G.dW i G.X
  have q2 := G.dW j G.X
  have q3 := G.dW k G.X
  rw [G.wx hi,zi] at q1
  rw [G.wx hj,zj] at q2
  rw [G.wx hk,zk] at q3
  have size := C.size
  obtain ⟨u,hu,zu⟩ : ∃ u ∈ G.Y, G.z u = 2 := by
    by_contra! no
    have eq (y : V) (hy : y ∈ G.Y) : d y = G.z y := by
      have l := C.z0 y; have r := C.triBound h hy; have := no y hy
      rw [dv y hy]
      rcases show G.z y = 0 ∨ G.z y = 1 by omega with e|e <;> rw [e] <;> decide
    rw [sum_congr rfl eq,sy] at ds
    omega
  have top (y : V) (hy : y ∈ G.Y) (zy : G.z y = 2) :
      G.A i y = 1 ∧ G.A j y = 1 ∧ G.A k y = 1 := by
    rw [G.symm i y,G.symm j y,G.symm k y]
    exact ⟨C.triAll h hy zy hi,C.triAll h hy zy hj,C.triAll h hy zy hk⟩
  obtain ⟨iu,ju,ku⟩ := top u hu zu
  have nu := nr u hu
  rw [iu,ju,ku,zu] at nu
  have nz := sum_nonneg (s := G.Y) (fun y _ => mul_nonneg (G.a0 u y) (C.z0 y))
  have hm : m = 10 := by have := G.d0 u G.X; omega
  have lim (x : V) (xx : x ∈ G.X) : G.D x G.X ≤ G.z x + 1 := by
    have b := C.capX xx hu
    have e : ∑ l ∈ G.X, G.E x l * G.A u l = G.D x G.X :=
      sum_congr rfl fun l hl => by rw [C.triAll h hu zu hl,mul_one]
    rw [e,G.symm x u,C.triAll h hu zu xx,zu] at b
    omega
  have li := lim i hi; have lj := lim j hj; have lk := lim k hk
  have small : G.E i j + G.E i k + G.E j k ≤ 4 := by
    by_contra! e
    have ti := (C.endpoint hi hu h zu (by omega)).2.2
    have tj := (C.endpoint hj hu h zu (by omega)).2.2
    have tk := (C.endpoint hk hu h zu (by omega)).2.2
    have odd := Int.odd_iff.mp (red_odd C.even G u (Int.odd_iff.mpr (by have := C.degY hu; omega)))
    obtain ⟨y,_,n⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ y, G.A u y*G.E u y ≠ 0 by omega)
    have ne := right_ne_zero_of_mul n
    have ay := (G.zero_one u y).resolve_left (left_ne_zero_of_mul n)
    have hy : y ∈ G.Y := by
      apply mem_compl.mpr
      rw [hx]
      simp only [mem_insert,mem_singleton]
      have := ti y ne; have := tj y ne; have := tk y ne
      rintro (rfl|rfl|rfl) <;> simp_all only [G.loopless,zero_ne_one]
    have z := cnt y hy
    rw [ti y ne,tj y ne,tk y ne] at z
    have r := single_le_sum (s := G.Y) (f := fun l => G.A u l * G.z l)
      (fun l _ => mul_nonneg (G.a0 u l) (C.z0 l)) hy
    rw [ay] at r
    have := G.d0 u G.X
    omega
  have wi := G.sumD i
  have wj := G.sumD j
  have wk := G.sumD k
  rw [G.wx hi,zi] at wi
  rw [G.wx hj,zj] at wj
  rw [G.wx hk,zk] at wk
  have bal (y : V) (hy : y ∈ G.Y) : (1-G.A j y)*G.E i y+G.A i y*G.E j y ≤
      5-G.E i j-G.E i k-G.E j k := by
    have r := G.commutator_eq p i j
    rw [G.xX hi,G.xX hj,C.sX,C.sX,← G.splitXY] at r
    have a : ∑ l ∈ G.X, (G.A i l * G.E l j - G.E i l * G.A l j) = G.E j k := by
      simp [hx,ij,ik,jk,G.ed,G.loopless,aij,aik,G.symm k j,ajk,G.E_symm k j]
    rw [a] at r
    have pt (l : V) (_ : l ∈ G.Y) : 0 ≤ (1-G.A j l)*G.E i l+G.A i l*G.E j l :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr (G.a1 j l)) (G.E_nonneg i l))
        (mul_nonneg (G.a0 i l) (G.E_nonneg j l))
    have v := single_le_sum pt hy
    simp_rw [fun l => G.E_symm l j, fun l => G.symm l j, sum_sub_distrib] at r
    simp only [sub_mul,one_mul,sum_add_distrib,sum_sub_distrib] at v
    simp_rw [fun l => mul_comm (G.A j l) (G.E i l)] at v
    have b := C.tx hi; have c := C.tx hj
    unfold D at wi di
    linarith only [v,r,b,c,zi,zj,wi,di]
  have missOne (y : V) (hy : y ∈ G.Y) (gy : G.z y = 1) (x : V) (xy : G.A x y = 0) :
      1 ≤ ∑ l ∈ G.Y, (1-G.A x l)*G.z l := by
    have b := single_le_sum (s := G.Y) (f := fun l => (1-G.A x l)*G.z l)
      (fun l _ => C.nonnegMiss x l) hy
    simpa [gy,xy] using b
  have avoid (y : V) (hy : y ∈ G.Y) (x : V) (xx : x ∈ G.X)
      (dx : G.D x G.X = 1 + G.z x) (fy : 0 < G.E x y) :
      G.z y ≤ 1 ∧ (∑ l ∈ G.Y, G.A y l*G.z l) + G.z y ≤ ∑ l ∈ G.Y, d l := by
    have yl : G.z y ≤ 1 := by
      by_contra! e
      have := C.triBound h hy
      have := (C.endpoint xx hy h (by omega) dx).1
      omega
    have pt (l : V) (hl : l ∈ G.Y) :
        G.A y l * G.z l + (if y = l then G.z y else 0) ≤ d l := by
      rw [dv l hl]
      have r := C.triBound h hl; have s := C.z0 l
      by_cases q : y = l
      · subst l; rw [if_pos rfl,G.loopless]; nlinarith
      rw [if_neg q]
      by_cases z : G.z l = 2
      · have a := (C.endpoint xx hl h z dx).2.1 y hy fy.ne'
        rw [G.symm y l,a,z]; decide
      nlinarith [G.a1 y l, mul_le_of_le_one_left s (G.a1 y l),show G.z l ≤ 1 by omega]
    have r := sum_le_sum pt
    rw [sum_add_distrib,sum_ite_eq,if_pos hy] at r
    exact ⟨yl,r⟩
  have col (y : V) (hy : y ∈ G.Y) :
      (G.E i j + G.E j k = 3 → G.E j y = 0) ∧
      (G.E i j + G.E i k = 4 → G.E i y = 0) ∧
      (G.E i j = 1 → G.E i k = 1 → G.E j k = 1 → G.A j y * G.E j y = 0) := by
    have t := cnt y hy
    have gy := C.z0 y
    have ey : G.D y G.X = G.E i y + G.E j y + G.E k y := by
      simp [D,hx,ij,ik,jk,G.E_symm y i,G.E_symm y j,G.E_symm y k,add_assoc]
    have ey' := G.dW y G.X
    rw [C.wy hy] at ey'
    have r := C.strongCap hi hy
    have s := C.strongCap hj hy
    have v := C.strongCap hk hy
    simp [hx,ij,ik,jk,G.ed,G.loopless,zi,zj,zk,G.symm j i,G.symm k i,G.symm k j,
      aij,aik,ajk,G.E_symm j i,G.E_symm k i,G.E_symm k j,G.symm y i,G.symm y j,G.symm y k,
      G.E_symm y i,G.E_symm y j,G.E_symm y k] at r s v
    refine noColumn _ _ _ _ _ (G.A k y) _ _ (G.E k y)
      (G.E_nonneg i j) (G.E_nonneg i k) (G.E_nonneg j k) ⟨by omega,by omega⟩
      ⟨by omega,by omega⟩ (by omega) small (G.zero_one i y) (G.zero_one j y) (G.zero_one k y)
      (G.E_nonneg i y) (G.E_nonneg j y) (G.E_nonneg k y) (by omega) (by omega) ?_
      (by linarith only [r,t]) (by linarith only [s,t]) (by linarith only [v,t]) (bal y hy) ?_
    · intro e
      have m1 := missOne y hy (by omega)
      exact ⟨fun a => by have := m1 i a; omega,fun a => by have := m1 j a; omega,
        fun a => by have := m1 k a; omega⟩
    · intro e
      have l := nr y hy
      rcases e with ⟨a,b⟩|⟨a,b⟩
      · obtain ⟨c,f⟩ := avoid y hy j hj (by omega) b
        omega
      · obtain ⟨c,f⟩ := avoid y hy i hi (by omega) b
        omega
  have e1 : G.E i j + G.E j k = 2 := by
    by_contra! e
    have v : G.D j G.Y = 0 := sum_eq_zero fun y hy => (col y hy).1 (by omega)
    omega
  have e2 : G.E i k + G.E j k = 2 := by omega
  have e3 : G.E i j + G.E i k < 4 := by
    by_contra! e
    have v : G.D i G.Y = 0 := sum_eq_zero fun y hy => (col y hy).2.1 (by omega)
    omega
  have e4 : G.E i j ≠ 1 := by
    intro e
    have v : ∑ y ∈ G.Y, G.A j y * G.E j y = 0 :=
      sum_eq_zero fun y hy => (col y hy).2.2 e (by omega) (by omega)
    have r := Int.even_iff.mp (red_parity G j)
    rw [← G.splitXY,v,G.degX hj] at r
    simp [hx,ij,ik,jk,G.loopless,G.symm j i,aij,ajk,G.E_symm j i,e,hm] at r
  have n1 := G.E_nonneg i j
  have n2 := G.E_nonneg i k
  have noD (y : V) (hy : y ∈ G.Y) : G.z y = 0 ∨ G.z y = 2 := by
    have nn (l : V) (hl : l ∈ G.Y) : 0 ≤ d l := by
      rw [dv l hl]; exact mul_nonneg (sub_nonneg.mpr (C.triBound h hl)) (C.z0 l)
    have v := row0 nn (by omega) hy
    rw [dv y hy] at v
    rcases mul_eq_zero.mp v with f|f <;> omega
  have pt (y : V) (hy : y ∈ G.Y) : 2*G.A i y ≤ G.z y + 2*G.D y G.X := by
    have := G.d0 y G.X
    have := G.a1 i y
    rcases noD y hy with z|z
    · have eq : ∑ l ∈ G.Y, G.A y l * G.z l = 2*∑ l ∈ G.Y, G.A y l * (G.z l/2) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro l hl
        rcases noD l hl with e|e <;> rw [e] <;> norm_num [mul_comm]
      have t := nr y hy
      rw [eq] at t
      have := G.zero_one i y
      omega
    omega
  have cross : ∑ y ∈ G.Y, G.D y G.X = G.D i G.Y + G.D j G.Y + G.D k G.Y := by
    change (∑ y ∈ G.Y, ∑ l ∈ G.X, G.E y l) = _
    rw [transposeSum _ _ G.E G.E_symm]
    simp [D,hx,ij,ik,jk,add_assoc]
  have last := sum_le_sum pt
  rw [sum_add_distrib,← mul_sum,← mul_sum,sy,cross] at last
  have txi := C.tx hi
  have := G.sumA i; have := G.degX hi
  unfold countA at *
  omega

private lemma three (h : G.h = 3) : False := by
  by_cases e : ∃ i ∈ G.X, G.z i = 1
  · obtain ⟨i,hi,z⟩ := e
    exact C.emptyThree h hi z
  push Not at e
  have two (i : V) (hi : i ∈ G.X) : 2 ≤ G.z i := by
    have := e i hi; have := C.xpos i hi; omega
  by_cases f : ∀ i ∈ G.X, G.z i = 3
  · exact C.completeThree h f
  push Not at f
  obtain ⟨v,hv,zv⟩ := f
  have nv : G.countA v G.X = 1 := by
    have := C.tx hv; have := C.upperX v hv; have := two v hv; omega
  obtain ⟨i,j,k,ij,ik,jk,hx⟩ := card_eq_three.mp (show G.X.card = 3 by unfold BookGraph.h at h; omega)
  have path (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (s : G.X = {a,b,c}) (u : G.A a b = 1) (w : G.A a c = 1) (r : G.A b c = 0) : False := by
    rcases le_total (G.E a c) (G.E a b) with l|l
    · exact C.pathThree h a b c ab ac bc s u w r l
    exact C.pathThree h a c b ac ab bc.symm (by rw [s]; ext; simp; tauto) w u (by rw [G.symm,r]) l
  have pos (x : V) (xx : x ∈ G.X) : 1 ≤ G.countA x G.X := by
    have := C.tx xx; have := two x xx; omega
  have pi := pos i (by simp [hx])
  have pj := pos j (by simp [hx])
  have pk := pos k (by simp [hx])
  simp [countA,hx,ij,ik,jk,G.loopless,G.symm j i,G.symm k i,G.symm k j] at pi pj pk
  have := G.a1 i j; have := G.a1 i k; have := G.a1 j k
  by_cases a : G.A i j = 0
  · exact path k i j ik.symm jk.symm ij (by rw [hx]; ext; simp; tauto)
      (by rw [G.symm]; omega) (by rw [G.symm]; omega) a
  by_cases b : G.A i k = 0
  · exact path j i k ij.symm jk ik (by rw [hx,insert_comm i j])
      (by rw [G.symm]; omega) (by omega) b
  by_cases c : G.A j k = 0
  · exact path i j k ij ik jk hx (by omega) (by omega) c
  have := G.a0 i j; have := G.a0 i k; have := G.a0 j k
  rw [hx] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with r|r|r <;> rw [r] at nv <;>
    simp [countA,hx,ij,ik,jk,G.loopless,G.symm j i,G.symm k i,G.symm k j] at nv <;> omega

end Classes

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

-- Count the walks from one low vertex through its normal neighbors,
-- weighted at the other end by its own deficit row.
private lemma cliqueFive (h : G.h = 5) (m8 : m = 8)
    (lo : ∀ i ∈ G.X, G.z i = 4) (zero : ∀ y ∈ G.Y, G.z y = 0) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < G.X.card by unfold BookGraph.h at h; omega)
  have nx : G.countA i G.X = 4 := by have := C.tx hi; have := lo i hi; omega
  have ny : G.countA i G.Y = 16 := by have := G.sumA i; have := G.degX hi; omega
  have nz (y : V) (hy : y ∈ G.Y) : G.countA y G.X = 2 := by
    have := C.ty hy; have := zero y hy; omega
  have dx : G.D i G.X = 0 := by
    have q := C.missedMass hi
    have a (k : V) (hk : k ∈ G.X) : G.A i k * G.z k = G.A i k * 4 := by rw [lo k hk]
    rw [sum_eq_zero (s := G.Y) (fun y hy => by rw [zero y hy,mul_zero]), lo i hi,
      sum_congr rfl a, ← sum_mul, sum_congr rfl lo, const_sum] at q
    change 0 = _ + 4 + G.countA i G.X * 4 - G.h * 4 at q
    omega
  have dy : G.D i G.Y = 8 := by have := G.sumD i; have := G.wx hi; have := lo i hi; omega
  have cap (y : V) (hy : y ∈ G.Y) :
      G.A i y * (∑ k ∈ G.Y, G.E i k * G.A y k) + 2*(G.A i y * G.E i y) ≤ 3*G.A i y := by
    have b := C.capacity hi hy
    rw [lo i hi,zero y hy] at b
    have v := sum_nonneg (s := G.X) (fun k _ => mul_nonneg (G.E_nonneg i k) (G.a0 y k))
    rcases G.zero_one i y with a|a <;> rw [a] at b ⊢ <;> linarith only [b,v]
  have need (k : V) (hk : k ∈ G.Y) :
      7*G.E i k ≤ G.E i k * (∑ y ∈ G.Y, G.A i y * G.A y k) + 2*(G.A i k * G.E i k) := by
    have e := G.A2split k i
    rw [G.A2_symm, C.pairY hi hk] at e
    have a := G.commonUpper k i G.X
    rw [if_pos hi,nz k hk,G.symm k i] at a
    have r := C.zlower k 4 (fun j hj => (lo j hj).ge)
    rw [nz k hk] at r
    have t := C.zy hk
    have f := G.dLe k hi
    rw [G.E_symm] at f
    have b : 7 ≤ (∑ y ∈ G.Y, G.A i y * G.A y k) + 2*G.A i k := by
      have u : (∑ y ∈ G.Y, G.A i y * G.A y k) = ∑ y ∈ G.Y, G.A k y * G.A i y :=
        sum_congr rfl fun y _ => by rw [G.symm y k,mul_comm]
      rw [u]
      have := zero k hk
      have := G.a1 i k
      omega
    linarith only [mul_le_mul_of_nonneg_right b (G.E_nonneg i k)]
  have sw : ∑ y ∈ G.Y, G.A i y * (∑ k ∈ G.Y, G.E i k * G.A y k) =
      ∑ k ∈ G.Y, G.E i k * (∑ y ∈ G.Y, G.A i y * G.A y k) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun y _ => by ring
  have c := sum_le_sum cap
  have b := sum_le_sum need
  rw [sum_add_distrib,sw,← mul_sum,← mul_sum] at c
  rw [sum_add_distrib,← mul_sum,← mul_sum] at b
  unfold D at dy
  unfold countA at ny
  omega

end Classes

private lemma pairSum {S : Finset V} {i j y : V} (hi : i ∈ S) (hj : j ∈ S)
    (ne : i ≠ j) (ci : G.A y i = 1) (cj : G.A y j = 1)
    (n : G.countA y S = 2) (f : V → ℤ) :
    ∑ k ∈ S, f k * G.A y k = f i + f j := by
  have b := mem_erase.mpr ⟨ne.symm,hj⟩
  rw [countA,← add_sum_erase _ _ hi,← add_sum_erase _ _ b,ci,cj] at n
  have off (k : V) (hk : k ∈ (S.erase i).erase j) : G.A y k = 0 :=
    row0 (s := (S.erase i).erase j) (f := G.A y) (fun l _ => G.a0 y l) (by omega) hk
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ b,ci,cj,
    sum_eq_zero (s := (S.erase i).erase j) (fun k hk => by rw [off k hk,mul_zero])]
  ring

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

private lemma fiveY (h : G.h = 5) {y : V} (hy : y ∈ G.Y) : G.z y = 0 ∨ G.z y = 1 := by
  have r := C.upperY hy 2 (fun i hi => by have := C.lowerX i hi; omega)
  have := G.d0 y G.X
  have := C.z0 y
  have := C.size
  omega

private lemma pairColumn (h : G.h = 5) {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.X)
    (a : G.A i j = 1) (lim : 3*G.z i < m)
    (zero : ∀ y ∈ G.Y, G.A y j = 1 → G.z y = 0) :
    G.E i j ≤ G.z i - 1 ∧
    ∀ k ∈ G.X, G.D k G.Y = 0 → G.z k ≤ G.E k i + G.E k j +
      (if k = i ∨ k = j then 3 else 0) := by
  have ne : i ≠ j := by rintro rfl; rw [G.loopless] at a; omega
  have r := G.A2split i j
  rw [pairX hi hj ne,a] at r
  have b := G.commonUpper i j G.X
  rw [if_pos hj,a] at b
  have := C.tx hi; have := G.dLe i hj; have := G.dW i G.X; have := G.wx hi
  obtain ⟨y,hy,n⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ y ∈ G.Y, G.A i y * G.A j y ≠ 0 by omega)
  have yi := (G.zero_one i y).resolve_left (left_ne_zero_of_mul n)
  have yj := (G.zero_one j y).resolve_left (right_ne_zero_of_mul n)
  have jy : G.A y j = 1 := by rw [G.symm,yj]
  have iy : G.A y i = 1 := by rw [G.symm,yi]
  have zy := zero y hy jy
  have ny : G.countA y G.X = 2 := by have := C.ty hy; omega
  have ps := G.pairSum hi hj ne iy jy ny
  constructor
  · have c := C.capX hi hy
    rw [ps,G.ed,yi,zy] at c
    omega
  intro k hk dk
  have ck : G.A k y = if k = i ∨ k = j then 1 else 0 := by
    by_cases e : k = i ∨ k = j
    · rw [if_pos e]; rcases e with e|e <;> rw [e] <;> assumption
    have q := ps (fun l => if k = l then (1 : ℤ) else 0)
    simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,if_pos hk,if_neg (not_or.mp e).1,
      if_neg (not_or.mp e).2,add_zero] at q
    rw [if_neg e,G.symm,q]
  have z (l : V) (hl : l ∈ G.Y) : G.E k l = 0 :=
    row0 (s := G.Y) (f := G.E k) (fun u _ => G.E_nonneg k u) dk hl
  have c := C.comm hk hy
  rw [← G.splitXY (fun l => G.E k l * G.A y l),ps,zy,z y hy,ck,
    sum_eq_zero (s := G.Y) (fun l hl => by rw [z l hl,zero_mul])] at c
  have w := sum_nonneg (s := univ) (fun u _ => mul_nonneg (G.a0 k u) (G.E_nonneg y u))
  split at c <;> rename_i e <;> simp only [e,↓reduceIte] <;> omega

omit C in
private lemma triangleNumbers (a b c d e f g h' l r s : ℤ)
    (q1 : a+b+c+d = 4) (q2 : a+e+f+g = 4) (q3 : b+e+h'+l = 4)
    (q4 : c+f+h'+r = 6) (sr : r+s = 4) (nn : 0 ≤ s)
    (c1 : c ≤ 1 ∧ 2 ≤ a+f ∧ 2 ≤ b+h') (c2 : d ≤ 1 ∧ 2 ≤ a+g ∧ 2 ≤ b+l)
    (c3 : f ≤ 1 ∧ 2 ≤ a+c ∧ 2 ≤ e+h') (c4 : g ≤ 1 ∧ 2 ≤ a+d ∧ 2 ≤ e+l)
    (c5 : h' ≤ 1 ∧ 2 ≤ b+c ∧ 2 ≤ e+f) (c6 : l ≤ 1 ∧ 2 ≤ b+d ∧ 2 ≤ e+g) :
    c = 1 ∧ d = 1 ∧ f = 1 ∧ g = 1 ∧ h' = 1 ∧ l = 1 ∧ s = 1 := by
  omega

set_option maxHeartbeats 2400000 in
private lemma thinFive (h : G.h = 5) {w : V} (hw : w ∈ G.X) (zw : G.z w = 2) : False := by
  let U := G.X.filter fun l => G.A w l = 1
  let T := G.X \ U
  have sub : U ⊆ G.X := filter_subset _ _
  have cu : U.card = 2 := by
    have e : (U.card : ℤ) = G.countA w G.X := by
      unfold U countA
      rw [← sum_boole]
      exact sum_congr rfl fun l _ => by rcases G.zero_one w l with a|a <;> simp [a]
    have := C.tx hw
    omega
  have ct : T.card = 3 := by
    rw [show T = G.X \ U by rfl,card_sdiff_of_subset sub,cu]
    unfold BookGraph.h at h
    omega
  have tsub : T ⊆ G.X := sdiff_subset
  have tmin (l : V) (hl : l ∈ T) : G.z l = 2 := by
    obtain ⟨lx,lu⟩ := mem_sdiff.mp hl
    have e := (G.zero_one w l).resolve_right (fun a => lu (mem_filter.mpr ⟨lx,a⟩))
    exact ((C.saturated hw (by omega)).2.2.1 l lx e).trans zw
  have massT : ∑ l ∈ T, G.z l = 6 := by rw [sum_congr rfl tmin,const_sum,ct]; decide
  obtain ⟨u,v,uv,us⟩ := card_eq_two.mp cu
  have uU : u ∈ U := by simp [us]
  have vU : v ∈ U := by simp [us]
  have hu := sub uU; have hv := sub vU
  have part (f : V → ℤ) : ∑ l ∈ G.X, f l = f u + f v + ∑ l ∈ T, f l := by
    rw [← G.csplit U f sub]
    change (∑ l ∈ U, f l) + ∑ l ∈ T, f l = _
    rw [us,sum_insert (by simpa using uv),sum_singleton]
  have zu := C.upperX u hu; have zv := C.upperX v hv
  have size := C.size
  have sy := sumZ (G := G)
  rw [part,massT] at sy
  have mt := C.mass
  obtain ⟨y,hy,gy⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ l ∈ G.Y, G.z l ≠ 0 by omega)
  have one (l : V) (hl : l ∈ G.Y) (gl : G.z l = 1) :
      G.A l u = 0 ∧ G.A l v = 0 := by
    have all (r : V) (hr : r ∈ T) : G.A l r = 1 := by
      rw [G.symm]; exact (C.saturated (tsub hr) (by rw [tmin r hr]; omega)).2.2.2 l hl (by omega)
    have q := C.ty hl
    rw [countA,part,sum_congr rfl all,const_sum,ct] at q
    have := G.a0 l u; have := G.a0 l v
    omega
  have oneT (l : V) (hl : l ∈ G.Y) (gl : G.z l = 1) (r : V) (hr : r ∈ T) :
      G.A r l = 1 := (C.saturated (tsub hr) (by rw [tmin r hr]; omega)).2.2.2 l hl (by omega)
  have y1 := (C.fiveY h hy).resolve_left gy
  have heavy (l : V) (hl : l ∈ U) : 2 < G.z l := by
    have e := C.lowerX l (sub hl)
    by_contra! a
    have b := (C.saturated (sub hl) (by omega)).2.2.2 y hy (by omega)
    rw [G.symm] at b
    have q := one y hy y1
    rw [us,mem_insert,mem_singleton] at hl
    rcases hl with f|f <;> rw [f] at b <;> omega
  have edge (r : V) (hr : r ∈ T) (l : V) (hl : l ∈ U) : G.A r l = 1 := by
    have a := (C.saturated (tsub hr) (by rw [tmin r hr]; omega)).2.2.1 l (sub hl)
    have := tmin r hr; have := heavy l hl
    exact (G.zero_one r l).resolve_left (by intro e; have := a e; omega)
  have blank (r : V) (hr : r ∈ T) (l : V) (hl : l ∈ T) : G.A r l = 0 := by
    have a := C.tx (tsub hr)
    rw [countA,part,edge r hr u uU,edge r hr v vU,tmin r hr] at a
    exact row0 (s := T) (f := G.A r) (fun k _ => G.a0 r k) (by omega) hl
  have col (r : V) (hr : r ∈ T) (l : V) (hl : l ∈ U) :
      G.E r l ≤ 1 ∧ ∀ t ∈ T, t ≠ r → 2 ≤ G.E t r + G.E t l := by
    have zr := tmin r hr
    have n (b : V) (hb : b ∈ G.Y) (a : G.A b l = 1) : G.z b = 0 := by
      rcases C.fiveY h hb with e|e
      · exact e
      have q := one b hb e
      rw [us,mem_insert,mem_singleton] at hl
      rcases hl with f|f <;> rw [f] at a <;> omega
    obtain ⟨ub,b⟩ := C.pairColumn h (tsub hr) (sub hl) (edge r hr l hl) (by omega) n
    refine ⟨by omega,?_⟩
    intro t ht tr
    have tl : t ≠ l := by have := tmin t ht; have := heavy l hl; rintro rfl; omega
    have q := b t (tsub ht) (C.saturated (tsub ht) (by rw [tmin t ht]; omega)).2.1
    rw [if_neg (not_or.mpr ⟨tr,tl⟩),tmin t ht] at q
    omega
  obtain ⟨i,j,k,ij,ik,jk,ts⟩ := card_eq_three.mp ct
  have hi : i ∈ T := by simp [ts]
  have hj : j ∈ T := by simp [ts]
  have hk : k ∈ T := by simp [ts]
  have same : G.z u = G.z v := by
    have xu := C.tx hu; have xv := C.tx hv
    have a (l : V) (hl : l ∈ T) : G.A u l = G.A v l := by
      rw [G.symm u l,G.symm v l,edge l hl u uU,edge l hl v vU]
    have eq : G.countA u G.X = G.countA v G.X := by
      unfold countA
      rw [part,part (G.A v),G.loopless,G.loopless,G.symm v u,zero_add,add_zero]
      exact congrArg (fun z : ℤ => G.A u v + z) (sum_congr rfl a)
    omega
  have hm : m = 8 ∧ G.z u = 4 ∧ G.z v = 4 := by
    have e := G.A2split i j
    rw [pairX (tsub hi) (tsub hj) ij,blank i hi j hj,part,edge i hi u uU,edge j hj u uU,
      edge i hi v vU,edge j hj v vU] at e
    have a := sum_nonneg (s := T) (fun l _ => mul_nonneg (G.a0 i l) (G.a0 j l))
    have b : ∑ l ∈ G.Y, G.z l ≤ ∑ l ∈ G.Y, G.A i l * G.A j l := by
      apply sum_le_sum
      intro l hl
      rcases C.fiveY h hl with g|g
      · rw [g]; exact mul_nonneg (G.a0 i l) (G.a0 j l)
      · rw [oneT l hl g i hi,oneT l hl g j hj,g,mul_one]
    have := (col j hj u uU).2 i hi ij
    have := (col i hi u uU).1
    omega
  have fullU (l : V) (hl : l ∈ U) (t : V) (ht : t ∈ G.X) (ne : l ≠ t) : G.A l t = 1 := by
    apply G.tightX (sub hl) _ ht ne
    have := C.tx (sub hl)
    rw [us,mem_insert,mem_singleton] at hl
    rcases hl with f|f <;> subst l <;> omega
  have eU : G.D u G.X = 6 := by
    have a : ∑ l ∈ G.Y, (1-G.A u l)*G.z l = ∑ l ∈ G.Y, G.z l := by
      apply sum_congr rfl
      intro l hl
      rcases C.fiveY h hl with e|e
      · simp [e]
      · rw [G.symm,(one l hl e).1]; ring
    rw [C.missedMass hu,part,G.loopless,fullU u uU v hv uv,part G.z,massT] at a
    have eq (l : V) (hl : l ∈ T) : G.A u l * G.z l = G.z l := by
      rw [G.symm,edge l hl u uU,one_mul]
    rw [sum_congr rfl eq,massT] at a
    omega
  have both : (∑ l ∈ G.Y, G.A u l * G.A v l) + G.E u v = 4 := by
    have e := G.A2split u v
    rw [pairX hu hv uv,fullU u uU v hv uv,part,G.loopless,G.loopless] at e
    have eq (l : V) (hl : l ∈ T) : G.A u l * G.A v l = 1 := by
      rw [G.symm u l,G.symm v l,edge l hl u uU,edge l hl v vU,mul_one]
    rw [sum_congr rfl eq,const_sum,ct] at e
    omega
  have totals (r : V) (hr : r ∈ T) : G.D r G.X = 4 := by
    have := (C.saturated (tsub hr) (by rw [tmin r hr]; omega)).1
    rw [tmin r hr] at this; omega
  have ti := totals i hi; have tj := totals j hj; have tk := totals k hk
  have iu := col i hi u uU; have iv := col i hi v vU
  have ju := col j hj u uU; have jv := col j hj v vU
  have ku := col k hk u uU; have kv := col k hk v vU
  have xi := iu.2 j hj ij.symm; have yi := iu.2 k hk ik.symm
  have xj := ju.2 i hi ij; have yj := ju.2 k hk jk.symm
  have xk := ku.2 i hi ik; have yk := ku.2 j hj jk
  have xi' := iv.2 j hj ij.symm; have yi' := iv.2 k hk ik.symm
  have xj' := jv.2 i hi ij; have yj' := jv.2 k hk jk.symm
  have xk' := kv.2 i hi ik; have yk' := kv.2 j hj jk
  rw [G.E_symm j i] at xi xi'
  rw [G.E_symm k i] at yi yi'
  rw [G.E_symm k j] at yj yj'
  simp only [D,part,ts,sum_insert,mem_insert,mem_singleton,ij,ik,jk,or_self,
    not_false_eq_true,sum_singleton,G.ed,G.E_symm j i,G.E_symm k i,G.E_symm k j,
    G.E_symm u i,G.E_symm u j,G.E_symm u k] at ti tj tk eU
  have nn := sum_nonneg (s := G.Y) (fun l _ => mul_nonneg (G.a0 u l) (G.a0 v l))
  obtain ⟨a,b,c,d,e,f,unique⟩ := triangleNumbers (G.E i j) (G.E i k) (G.E i u) (G.E i v)
    (G.E j k) (G.E j u) (G.E j v) (G.E k u) (G.E k v) (G.E u v) _
    (by linarith only [ti]) (by linarith only [tj]) (by linarith only [tk]) (by linarith only [eU])
    (by linarith only [both]) nn ⟨iu.1,xi,yi⟩ ⟨iv.1,xi',yi'⟩ ⟨ju.1,xj,yj⟩ ⟨jv.1,xj',yj'⟩
      ⟨ku.1,xk,yk⟩ ⟨kv.1,xk',yk'⟩
  have units (r : V) (hr : r ∈ T) : G.E r u = 1 ∧ G.E r v = 1 := by
    rw [ts,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with w'|w'|w' <;> rw [w'] <;> exact ⟨by assumption,by assumption⟩
  obtain ⟨l,hl,n⟩ := exists_ne_zero_of_sum_ne_zero (unique.trans_ne one_ne_zero)
  have ul := (G.zero_one u l).resolve_left (left_ne_zero_of_mul n)
  have vl := (G.zero_one v l).resolve_left (right_ne_zero_of_mul n)
  have lu : G.A l u = 1 := (G.symm l u).trans ul
  have lv : G.A l v = 1 := (G.symm l v).trans vl
  have zl : G.z l = 0 := (C.fiveY h hl).resolve_right (fun g => by have := one l hl g; omega)
  have nl : G.countA l G.X = 2 := by have := C.ty hl; omega
  have zf (r : V) (hr : r ∈ T) (x : V) (xx : x ∈ G.Y) : G.E r x = 0 := by
    have q := (C.saturated (tsub hr) (by rw [tmin r hr]; omega)).2.1
    exact row0 (s := G.Y) (f := G.E r) (fun b _ => G.E_nonneg r b) q xx
  have avoid (r : V) (hr : r ∈ T) (x : V) (ex : G.E l x ≠ 0) : G.A r x = 0 := by
    have t := C.comm (tsub hr) hl
    have r0 : G.A r l = 0 := by
      have q := G.pairSum hu hv uv lu lv nl (fun b => if r = b then (1 : ℤ) else 0)
      have ru : r ≠ u := fun h' => (mem_sdiff.mp hr).2 (h'.symm ▸ uU)
      have rv : r ≠ v := fun h' => (mem_sdiff.mp hr).2 (h'.symm ▸ vU)
      simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,if_pos (tsub hr),if_neg ru,if_neg rv,add_zero] at q
      rw [G.symm,q]
    rw [← G.splitXY (fun b => G.E r b * G.A l b),G.pairSum hu hv uv lu lv nl,
      (units r hr).1,(units r hr).2,sum_eq_zero (s := G.Y) (fun b hb => by rw [zf r hr b hb,zero_mul]),
      zl,tmin r hr,r0,zf r hr l hl] at t
    norm_num at t
    exact (mul_eq_zero.mp (row0 (s := univ) (f := fun b => G.A r b * G.E l b)
      (fun b _ => mul_nonneg (G.a0 r b) (G.E_nonneg l b)) t (mem_univ x))).resolve_right ex
  obtain ⟨x,_,ex⟩ := exists_ne_zero_of_sum_ne_zero
    (show G.w l ≠ 0 by rw [C.wy hl,zl]; decide)
  have off : ∑ r ∈ T, G.A x r = 0 := sum_eq_zero fun r hr => (G.symm x r).trans (avoid r hr x ex)
  have xx : x ∈ G.Y := by
    rcases G.xy x with s|s
    · have q := C.tx s; rw [countA,part,off] at q
      by_cases xu : x ∈ U
      · have := heavy x xu; have := G.a1 x u; have := G.a1 x v; omega
      exact (ex ((G.E_symm l x).trans (zf x (mem_sdiff.mpr ⟨s,xu⟩) l hl))).elim
    · exact s
  have q := C.ty xx
  rw [countA,part,off,G.symm x u,G.symm x v] at q
  have := G.a1 u x; have := G.a1 v x; have := C.z0 x
  have xl : l ≠ x := by rintro rfl; exact ex (G.ed _)
  have t := two_terms (s := G.Y) (f := fun r => G.A u r * G.A v r)
    (fun r _ => mul_nonneg (G.a0 u r) (G.a0 v r)) hl xx xl
  rw [ul,vl,show G.A u x = 1 by omega,show G.A v x = 1 by omega] at t
  omega

end Classes

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

set_option maxHeartbeats 1200000 in
private lemma denseFive (h : G.h = 5) (lo : ∀ i ∈ G.X, 3 ≤ G.z i) : False := by
  have up (i : V) (hi : i ∈ G.X) : G.z i ≤ 4 := by have := C.upperX i hi; omega
  have sx : ∑ i ∈ G.X, G.z i ≤ 20 := by
    have e := sum_le_sum up
    rw [const_sum] at e
    change _ ≤ G.h * 4 at e
    omega
  have size := C.size
  have s := sumZ (G := G)
  have a := C.mass
  by_cases zero : ∀ y ∈ G.Y, G.z y = 0
  · rw [sum_eq_zero zero] at s
    exact C.cliqueFive h (by omega)
      (fun i hi => eqrow up (by rw [const_sum]; change G.h * 4 ≤ _; omega) hi) zero
  push Not at zero
  obtain ⟨y,hy,ny⟩ := zero
  have gy := (C.fiveY h hy).resolve_left ny
  have b := C.upperY hy 3 lo
  have := G.d0 y G.X
  have hm : m = 10 := by omega
  have n : G.countA y G.X = 3 := by have := C.ty hy; omega
  have light (i : V) (hi : i ∈ G.X) (iy : G.A y i = 1) : G.z i = 3 := by
    have t := C.weightedTerm y hi lo
    rw [iy,n] at t
    have := C.zy hy
    have := lo i hi
    omega
  have total : ∑ i ∈ G.X, G.z i = 16 := by
    have lb := sum_le_sum lo
    have ub := sum_le_sum (s := G.X) (f := G.z) (g := fun i => 4-G.A y i)
      (fun i hi => by
        have := up i hi
        rcases G.zero_one y i with e|e
        · omega
        · have := light i hi e; omega)
    rw [const_sum] at lb
    rw [sum_sub_distrib,const_sum] at ub
    change G.h * 3 ≤ _ at lb
    change _ ≤ G.h * 4 - G.countA y G.X at ub
    let B := fun i j => if i ∈ G.X ∧ j ∈ G.X then G.A i j else 0
    have ev := even_sym B (by
      intro i j
      simp only [B,G.symm i j,and_comm]) (by intro i; simp [B,G.loopless])
    have eq (i : V) : ∑ j, B i j = if i ∈ G.X then G.z i else 0 := by
      by_cases e : i ∈ G.X
      · simp only [B,e,true_and,← sum_filter,filter_mem_eq_inter,univ_inter,if_true]
        change G.countA i G.X = _
        have := C.tx e; omega
      simp [B,e]
    simp_rw [eq,← sum_filter,filter_mem_eq_inter,univ_inter] at ev
    have := Int.even_iff.mp ev
    omega
  obtain ⟨v,hv,zv⟩ : ∃ v ∈ G.X, G.z v = 4 := by
    by_contra! e
    have r := sum_le_sum (s := G.X) (f := G.z) (g := fun _ => (3 : ℤ))
      (fun i hi => by have := up i hi; have := e i hi; omega)
    rw [const_sum] at r
    change _ ≤ G.h * 3 at r
    omega
  have nx : G.countA v G.X = 4 := by have := C.tx hv; omega
  have nyv : G.countA v G.Y = 20 := by have := G.sumA v; have := G.degX hv; omega
  have nv (k : V) (hk : k ∈ G.Y) (e : G.A k v = 1) : G.z k = 0 := by
    have t := C.weightedTerm k hv lo
    rw [e,zv] at t
    have := C.zy hk; have := C.ty hk; have := G.d0 k G.X; have := C.z0 k
    omega
  have gz (k : V) (hk : k ∈ G.Y) : G.z k ≤ 1-G.A v k := by
    have := C.fiveY h hk
    rw [G.symm]
    have := nv k hk
    rcases G.zero_one k v with e|e <;> omega
  have sr : ∑ k ∈ G.Y, G.z k = 8 := by omega
  have full (i : V) (hi : i ∈ G.X) (ne : v ≠ i) : G.A v i = 1 :=
    G.tightX hv (by omega) hi ne
  have wt (i : V) (hi : i ∈ G.X) : G.z i = 3 + if v = i then 1 else 0 := by
    have l (k : V) (hk : k ∈ G.X) : (3 : ℤ) + (if v = k then 1 else 0) ≤ G.z k := by
      by_cases e : v = k
      · subst k; rw [if_pos rfl]; omega
      rw [if_neg e,add_zero]; exact lo k hk
    symm
    apply eqrow l _ hi
    rw [sum_add_distrib,const_sum,sum_ite_eq,if_pos hv,total]
    change _ ≤ G.h * 3 + 1
    omega
  have dx : G.D v G.X = 8 := by
    have zl (i : V) (hi : i ∈ G.X) : G.A v i * G.z i = 3 * G.A v i := by
      by_cases e : v = i
      · subst i; simp [G.loopless]
      rw [wt i hi,if_neg e]; ring
    have zn (k : V) (hk : k ∈ G.Y) : G.A v k * G.z k = 0 := by
      rw [G.symm]
      rcases G.zero_one k v with e|e
      · simp [e]
      · simp [nv k hk e]
    have r := C.zx hv
    rw [Z,← G.splitXY,sum_congr rfl zl,← mul_sum,sum_eq_zero zn] at r
    unfold countA at nx
    omega
  have dy : G.D v G.Y = 0 := by have := G.sumD v; have := G.wx hv; omega
  have ez (k : V) (hk : k ∈ G.Y) : G.E v k = 0 :=
    row0 (s := G.Y) (f := G.E v) (fun l _ => G.E_nonneg v l) dy hk
  have ev (i : V) (hi : i ∈ G.X) : G.E v i = 2*G.A v i := by
    have ub (l : V) (hl : l ∈ G.X) : G.E v l ≤ 2*G.A v l := by
      by_cases e : v = l
      · subst l; simp [G.ed,G.loopless]
      have z := wt l hl
      rw [if_neg e] at z
      have q := (C.pairColumn h hl hv (by rw [G.symm,full l hl e]) (by omega) nv).1
      rw [G.E_symm,full l hl e]
      omega
    apply eqrow ub _ hi
    rw [← mul_sum]
    change 2*G.countA v G.X ≤ G.D v G.X
    omega
  have count (k : V) (hk : k ∈ G.Y) : ∑ l, G.A v l * G.E k l = 3*G.z k + G.A v k := by
    have r := C.comm hv hk
    have eq (l : V) (hl : l ∈ G.X) : G.E v l * G.A k l =
        2*G.A k l - (if v = l then 2*G.A v k else 0) := by
      by_cases e : v = l
      · subst l; simp [G.ed,G.symm k v]
      rw [ev l hl,full l hl e,if_neg e]; ring
    rw [← G.splitXY (fun l => G.E v l * G.A k l), sum_congr rfl eq, sum_sub_distrib,
      ← mul_sum,sum_ite_eq,if_pos hv,sum_eq_zero (s := G.Y) (fun l hl => by rw [ez l hl,zero_mul]),
      zv,ez k hk] at r
    have t := C.ty hk
    unfold countA at t
    linarith only [r,t,h]
  -- The eight normals of weight one require 24 deficit units across the cut.
  -- Each of the twenty normal neighbors of v can supply at most one.
  have supply (k : V) (hk : k ∈ G.Y) :
      3*G.z k ≤ G.z k*(∑ l ∈ G.Y, G.A v l * G.E k l) := by
    rcases C.fiveY h hk with e|e
    · simp [e]
    have r := count k hk
    rw [← G.splitXY,e] at r
    have z := C.zy hk
    have w := C.zlower k 3 lo
    have t := C.ty hk
    have q : ∑ l ∈ G.X, G.A v l * G.E k l ≤ G.D k G.X :=
      sum_le_sum fun l _ => mul_le_of_le_one_left (G.E_nonneg k l) (G.a1 v l)
    rw [e]
    have := G.a0 v k
    omega
  have demand (l : V) (hl : l ∈ G.Y) :
      G.A v l * (∑ k ∈ G.Y, G.z k * G.E l k) ≤ G.A v l := by
    rcases G.zero_one v l with e|e
    · simp [e]
    have q := sum_le_sum (s := G.Y) (fun k hk =>
      mul_le_mul_of_nonneg_right (gz k hk) (G.E_nonneg l k))
    have nn (k : V) (_ : k ∈ G.X) := mul_nonneg (sub_nonneg.mpr (G.a1 v k)) (G.E_nonneg l k)
    have r := G.splitXY (fun k => (1-G.A v k)*G.E l k)
    have b : ∑ k, (1-G.A v k)*G.E l k = G.w l - (3*G.z l + G.A v l) := by
      simp only [sub_mul,one_mul,sum_sub_distrib,count l hl,w]
    rw [b,C.wy hl,e] at r
    have := sum_nonneg nn
    have := C.z0 l
    rw [e,one_mul]
    omega
  have sw : ∑ k ∈ G.Y, G.z k*(∑ l ∈ G.Y, G.A v l * G.E k l) =
      ∑ l ∈ G.Y, G.A v l * (∑ k ∈ G.Y, G.z k * G.E l k) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [G.E_symm k l]; ring
  have q := sum_le_sum supply
  rw [sw,← mul_sum,sr] at q
  have lim : _ ≤ G.countA v G.Y := sum_le_sum demand
  omega

private lemma five (h : G.h = 5) : False := by
  by_cases e : ∃ w ∈ G.X, G.z w = 2
  · obtain ⟨w,hw,zw⟩ := e
    exact C.thinFive h hw zw
  push Not at e
  exact C.denseFive h fun i hi => by have := C.lowerX i hi; have := e i hi; omega

end Classes

include G in
private theorem impossibleOrders (size : m = 8 ∨ m = 10) : False := by
  have hm : Even m := by rcases size with h|h <;> rw [h] <;> decide
  have ub : m ≤ 10 := by omega
  by_cases top : ∃ i, G.x p i = 1
  · obtain ⟨i,hi⟩ := top
    exact G.nonregular size 1 (Or.inr rfl) (G.highRegular hm ub i hi)
  push Not at top
  have mx (i : V) : G.x p i ≤ 0 := by have := G.max_one hm ub i; have := top i; omega
  have two (i : V) : G.x p i = -1 ∨ G.x p i = 0 := by
    have := G.lowRange hm size mx i; have := mx i; omega
  by_cases reg : ∃ i, G.x p i = 0
  · have C : Classes G := ⟨hm,size,two,reg⟩
    rcases C.small with h|h|⟨h,e⟩
    · exact C.three h
    · exact C.five h
    · exact C.seven h e
  exact G.nonregular size (-1) (Or.inl rfl) fun i => (two i).resolve_right (fun e => reg ⟨i,e⟩)

end UniversalCompass.BookGraph

theorem r_b8_b14_le_45 (G : UniversalCompass.BookGraph 45 8 14) : False :=
  UniversalCompass.BookGraph.impossibleOrders (m := 8) G (Or.inl rfl)

theorem r_b10_b16_le_53 (G : UniversalCompass.BookGraph 53 10 16) : False :=
  UniversalCompass.BookGraph.impossibleOrders (m := 10) G (Or.inr rfl)

#print axioms r_b8_b14_le_45
#print axioms r_b10_b16_le_53
