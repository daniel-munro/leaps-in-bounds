module
public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.SimpRw

@[expose] public section

namespace LeapsInBounds.Proofs.B410

section
-- The matrix model and deficit identities used here are adapted from BookRamseyWeighted.
open scoped BigOperators

variable {N : ℕ}

def deg (A : Fin N → Fin N → ℤ) (i : Fin N) : ℤ :=
  ∑ j, A i j

def common (A : Fin N → Fin N → ℤ) (i j : Fin N) : ℤ :=
  ∑ k, A i k * A k j

def blueAdj (A : Fin N → Fin N → ℤ) (i j : Fin N) : ℤ :=
  if i = j then 0 else 1 - A i j

def deficit (r b : ℤ) (A : Fin N → Fin N → ℤ) (i j : Fin N) : ℤ :=
  deg A i + deg A j - ((N : ℤ) - 2 - b) +
    A i j * (((N : ℤ) - 2 - b) + r - deg A i - deg A j) - common A i j +
    (if i = j then ((N : ℤ) - 2 - b) - deg A i else 0)

def rowDeficit (r b : ℤ) (A : Fin N → Fin N → ℤ) (i : Fin N) : ℤ :=
  ∑ j, deficit r b A i j

def beta (N : ℕ) (r b d : ℤ) : ℤ :=
  (2 * (N : ℤ) + ((N : ℤ) - 2 - b) + r - 1) * d - ((N : ℤ) - 1) * ((N : ℤ) - 2 - b) - 3 * d ^ 2

structure Avoiding (r b : ℤ) (A : Fin N → Fin N → ℤ) : Prop where
  symm : ∀ i j, A i j = A j i
  loopless : ∀ i, A i i = 0
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  red_cap : ∀ i j, A i j = 1 → common A i j ≤ r
  blue_cap : ∀ i j, i ≠ j → A i j = 0 → common (blueAdj A) i j ≤ b

variable {r b : ℤ} {A : Fin N → Fin N → ℤ}

theorem red_ne (h : Avoiding r b A) {i j : Fin N} (hr : A i j = 1) : i ≠ j := by
  intro he
  subst j
  have hz := h.loopless i
  omega

theorem deg_nonneg (h : Avoiding r b A) (i : Fin N) : 0 ≤ deg A i :=
  Finset.sum_nonneg (fun j _ => by rcases h.binary i j with hb | hb <;> omega)

theorem deficit_diag (h : Avoiding r b A) (i : Fin N) : deficit r b A i i = 0 := by
  have hc : common A i i = deg A i := by
    unfold common deg
    apply Finset.sum_congr rfl
    intro k _
    rw [h.symm k i]
    rcases h.binary i k with hb | hb <;> simp [hb]
  unfold deficit
  rw [h.loopless i, hc, ite_eq_left rfl]
  ring

theorem red_common (h : Avoiding r b A) (i j : Fin N) (hr : A i j = 1) :
    common A i j = r - deficit r b A i j := by
  unfold deficit
  rw [hr, ite_eq_right (red_ne h hr)]
  ring

theorem blue_pair_red_common (r b : ℤ) (i j : Fin N) (hne : i ≠ j) (hb : A i j = 0) :
    common A i j = deg A i + deg A j - ((N : ℤ) - 2 - b) - deficit r b A i j := by
  unfold deficit
  rw [hb, ite_eq_right hne]
  ring

theorem blue_common_on_pair (h : Avoiding r b A) (i j : Fin N) (hne : i ≠ j) :
    common (blueAdj A) i j = (N : ℤ) - 2 - deg A i - deg A j + 2 * A i j + common A i j := by
  have hterm (k : Fin N) : blueAdj A i k * blueAdj A k j =
      1 - A i k - A j k + A i k * A k j -
        (if k = i then 1 - A i j else 0) - (if k = j then 1 - A i j else 0) := by
    by_cases hi : k = i
    · subst k
      simp [blueAdj, hne, h.loopless, h.symm j i]
    · by_cases hj : k = j
      · subst k
        simp [blueAdj, hne, Ne.symm hne, h.loopless]
      · simp only [blueAdj, ite_eq_right (Ne.symm hi), ite_eq_right hj, ite_eq_right hi, h.symm k j]
        ring
  unfold common deg
  rw [show (∑ k, blueAdj A i k * blueAdj A k j) = _ from
    Finset.sum_congr rfl (fun k _ => hterm k)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

theorem deficit_nonnegative (h : Avoiding r b A) (i j : Fin N) : 0 ≤ deficit r b A i j := by
  by_cases he : i = j
  · subst j
    simp [deficit_diag h]
  · rcases h.binary i j with hz | ho
    · have hcap := h.blue_cap i j he hz
      rw [blue_common_on_pair h i j he, hz, blue_pair_red_common r b i j he hz] at hcap
      linarith
    · have hcap := h.red_cap i j ho
      rw [red_common h i j ho] at hcap
      omega

theorem row_deficit_nonnegative (h : Avoiding r b A) (i : Fin N) : 0 ≤ rowDeficit r b A i :=
  Finset.sum_nonneg (fun j _ => deficit_nonnegative h i j)

theorem common_row_sum (A : Fin N → Fin N → ℤ) (i : Fin N) :
    (∑ j, common A i j) = ∑ k, A i k * deg A k := by
  unfold common deg
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem deficit_row_sum (r b : ℤ) (A : Fin N → Fin N → ℤ) (i : Fin N) :
    rowDeficit r b A i =
      ((N : ℤ) + ((N : ℤ) - 2 - b) + r - 1) * deg A i + (∑ j, deg A j) - ((N : ℤ) - 1) * ((N : ℤ) - 2 - b) -
      (deg A i) ^ 2 - 2 * (∑ j, A i j * deg A j) := by
  have hpoint (j : Fin N) : deficit r b A i j =
      (deg A i - ((N : ℤ) - 2 - b)) + deg A j + (((N : ℤ) - 2 - b) + r - deg A i) * A i j -
        A i j * deg A j - common A i j + (if i = j then ((N : ℤ) - 2 - b) - deg A i else 0) := by
    unfold deficit
    ring
  have hs : (∑ j, A i j) = deg A i := rfl
  have hc := common_row_sum A i
  unfold rowDeficit
  rw [Finset.sum_congr rfl (fun j _ => hpoint j)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hs, hc]
  ring

theorem global_deficit_sum (r b : ℤ) (hs : ∀ i j, A i j = A j i) :
    (∑ i, rowDeficit r b A i) = ∑ i, beta N r b (deg A i) := by
  have hsw : (∑ i, ∑ j, A i j * deg A j) = ∑ j, (deg A j) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, pow_two]
    congr 1
    unfold deg
    exact Finset.sum_congr rfl (fun i _ => hs i j)
  rw [Finset.sum_congr rfl (fun i _ => deficit_row_sum r b A i)]
  unfold beta
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsw]
  ring

open LeapsInBounds.BookRamsey

noncomputable def graphMatrix (G : SimpleGraph (Fin N)) (i j : Fin N) : ℤ := by
  classical
  exact if G.Adj i j then 1 else 0

@[simp] theorem graphMatrix_one_iff (G : SimpleGraph (Fin N)) (i j : Fin N) :
    graphMatrix G i j = 1 ↔ G.Adj i j := by
  classical
  by_cases ha : G.Adj i j <;> simp [graphMatrix, ha]

@[simp] theorem graphMatrix_zero_iff (G : SimpleGraph (Fin N)) (i j : Fin N) :
    graphMatrix G i j = 0 ↔ ¬G.Adj i j := by
  classical
  by_cases ha : G.Adj i j <;> simp [graphMatrix, ha]

theorem graphMatrix_symm (G : SimpleGraph (Fin N)) (i j : Fin N) :
    graphMatrix G i j = graphMatrix G j i := by
  classical
  unfold graphMatrix
  by_cases ha : G.Adj i j
  · simp [ha, G.adj_symm ha]
  · have hnot : ¬ G.Adj j i := fun hh => ha (G.adj_symm hh)
    simp [ha, hnot]

theorem graphMatrix_compl (G : SimpleGraph (Fin N)) :
    blueAdj (graphMatrix G) = graphMatrix Gᶜ := by
  classical
  funext i j
  by_cases he : i = j
  · subst j
    simp [blueAdj, graphMatrix]
  · by_cases ha : G.Adj i j <;> simp [blueAdj, graphMatrix, he, ha, SimpleGraph.compl_adj]

theorem hasBook_of_common_ge {m : ℕ} (G : SimpleGraph (Fin N)) (i j : Fin N) (ha : G.Adj i j)
    (hm : (m : ℤ) ≤ common (graphMatrix G) i j) : HasBook G m := by
  classical
  let pages := Finset.univ.filter (fun k : Fin N => G.Adj i k ∧ G.Adj j k)
  have hcount : common (graphMatrix G) i j = (pages.card : ℤ) := by
    unfold common
    calc
      (∑ k : Fin N, graphMatrix G i k * graphMatrix G k j) =
          ∑ k : Fin N, if G.Adj i k ∧ G.Adj j k then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        have hs : G.Adj k j ↔ G.Adj j k := ⟨G.adj_symm, G.adj_symm⟩
        by_cases hi : G.Adj i k <;> by_cases hj : G.Adj j k <;>
          simp [graphMatrix, hi, hj, hs]
      _ = (pages.card : ℤ) := by
        rw [← Finset.sum_filter]
        simp [pages]
  rw [hcount] at hm
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (show m ≤ pages.card by exact_mod_cast hm)
  exact ⟨i, j, ha, s, hcard, fun w hw => (Finset.mem_filter.mp (hs hw)).2⟩

theorem avoiding_graphMatrix {m n : ℕ} (hm : (m : ℤ) = r + 1) (hn : (n : ℤ) = b + 1)
    (G : SimpleGraph (Fin N)) (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) :
    Avoiding r b (graphMatrix G) := by
  refine ⟨graphMatrix_symm G, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j
    classical
    by_cases h : G.Adj i j <;> simp [graphMatrix, h]
  · intro i j he
    by_contra! hcount
    exact hr (hasBook_of_common_ge G i j ((graphMatrix_one_iff G i j).mp he) (by omega))
  · intro i j hne he
    by_contra! hcount
    rw [graphMatrix_compl] at hcount
    exact hb (hasBook_of_common_ge Gᶜ i j ⟨hne, (graphMatrix_zero_iff G i j).mp he⟩
      (by omega))

theorem upperBound_of_no_avoiding {m n : ℕ} (hm : (m : ℤ) = r + 1) (hn : (n : ℤ) = b + 1)
    (h : ∀ A : Fin N → Fin N → ℤ, ¬ Avoiding r b A) : UpperBound m n N := by
  classical
  intro G
  by_cases hr : HasBook G m
  · exact Or.inl hr
  · right
    by_contra hb
    exact h (graphMatrix G) (avoiding_graphMatrix hm hn G hr hb)

def redNeighbors (A : Fin N → Fin N → ℤ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => A i j = 1)

def redCommon (A : Fin N → Fin N → ℤ) (i j : Fin N) : Finset (Fin N) :=
  redNeighbors A i ∩ redNeighbors A j

@[simp] theorem mem_redNeighbors {A : Fin N → Fin N → ℤ} {i j : Fin N} :
    j ∈ redNeighbors A i ↔ A i j = 1 := by simp [redNeighbors]

@[simp] theorem mem_redCommon {A : Fin N → Fin N → ℤ} {i j k : Fin N} :
    k ∈ redCommon A i j ↔ A i k = 1 ∧ A j k = 1 := by simp [redCommon]

def ind (s : Finset (Fin N)) (i : Fin N) : ℤ := if i ∈ s then 1 else 0

theorem sum_ind (s : Finset (Fin N)) : (∑ i, ind s i) = (s.card : ℤ) := by
  unfold ind
  rw [← Finset.sum_filter]
  simp

theorem card_redCommon (h : Avoiding r b A) (i j : Fin N) :
    ((redCommon A i j).card : ℤ) = common A i j := by
  rw [← sum_ind, common]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.symm k j]
  rcases h.binary i k with hi | hi <;>
    rcases h.binary j k with hj | hj <;> simp [ind, hi, hj]

end

-- Local page counts adapted from BookRamseyRow4.
abbrev V := Fin 28
abbrev M := V → V → ℤ
abbrev Avoid (A : M) := Avoiding 3 9 A

theorem Gram.Apos {A : M} (h : Avoid A) (i j) : 0 ≤ A i j :=
  (h.binary i j).elim (fun e => e.ge) (fun e => e ▸ zero_le_one)

open Finset

def cX {N : ℕ} (A : Fin N → Fin N → ℤ) (i j) := ∑ k, A i k * A j k

variable {N : ℕ} {A : Fin N → Fin N → ℤ} {r b : ℤ}

theorem common_eq_cX (h : Avoiding r b A) (x y : Fin N) : common A x y = cX A x y := by
  unfold common cX
  apply sum_congr rfl
  intro w _
  rw [h.symm w y]

theorem cap_blue (n : ℤ) (h : Avoiding 3 (n - 1) A) {x y : Fin N} (hne : x ≠ y) (hxy : A x y = 0) :
    common A x y ≤ deg A x + deg A y - ((N : ℤ) - 1 - n) := by
  have := deficit_nonnegative h x y
  unfold deficit at this
  rw [hxy] at this
  simp only [hne, ite_false] at this
  linarith

theorem tri_sum (h : Avoiding r b A) (x y z : Fin N) :
    deg A x + deg A y + deg A z - common A x y - common A y z - common A x z ≤ (N : ℤ) := by
  have pt : ∀ w, A x w + A y w + A z w - A x w * A y w - A y w * A z w - A x w * A z w ≤ 1 := by
    intro w
    rcases h.binary x w with e1 | e1 <;> rcases h.binary y w with e2 | e2 <;>
      rcases h.binary z w with e3 | e3 <;> rw [e1, e2, e3] <;> norm_num
  have hs := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hs
  rw [common_eq_cX h, common_eq_cX h, common_eq_cX h]
  simp only [deg, cX]
  linarith

def k4g (A : Fin N → Fin N → ℤ) (a c d e w : Fin N) : ℤ :=
  1 + (A a w * A c w + A a w * A d w + A a w * A e w + A c w * A d w + A c w * A e w + A d w * A e w) -
    (A a w + A c w + A d w + A e w)

-- Four neighbourhoods contribute 1,0,0,1,3 at multiplicities 0 through 4.
theorem slack_sum {A : M} (h : Avoid A) (a c d e : V) :
    ∑ w, k4g A a c d e w = 28 +
      (common A a c + common A a d + common A a e + common A c d + common A c e + common A d e)
      - (deg A a + deg A c + deg A d + deg A e) := by
  simp only [k4g,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,common_eq_cX h,cX,deg]
  norm_num

theorem slack_pos {A : M} (h : Avoid A) (a c d e w : V) : 0 ≤ k4g A a c d e w := by
  unfold k4g
  rcases h.binary a w with x | x <;> rcases h.binary c w with y | y <;>
    rcases h.binary d w with z | z <;> rcases h.binary e w with t | t <;>
    rw [x,y,z,t] <;> norm_num

theorem pages {A : M} (h : Avoid A) {u i a b} (ui : A u i = 1) (ua : A u a = 1)
    (ub : A u b = 1) (ia : A i a = 1) (ib : A i b = 1) (w : V) (_ : w ∈ univ) :
    (if w = u then 1 else 0) + (if w = i then 1 else 0) ≤ k4g A u i a b w := by
  have diff := red_ne h ui
  by_cases wu : w = u
  · subst w
    simp [k4g,h.loopless,h.symm i u,h.symm a u,h.symm b u,ua,ub,ui,diff]
  by_cases wi : w = i
  · subst w
    simp [k4g,h.loopless,h.symm a i,h.symm b i,ia,ib,ui,diff.symm]
  simpa [wu,wi] using slack_pos h u i a b w

theorem two_page_bound {A : M} (h : Avoid A) {o x y z} (ox : A o x = 1) (oy : A o y = 1)
    (oz : A o z = 1) (xy : A x y = 1) (xz : A x z = 1) (yz : A y z = 0) (ne : y ≠ z) :
    deg A o + deg A x ≤ 15 + common A o x + common A o y + common A o z := by
  have s := sum_le_sum (pages h ox oy oz xy xz)
  rw [slack_sum h] at s
  simp [sum_add_distrib] at s
  have bl := cap_blue 10 h ne yz
  norm_num at bl
  linarith [h.red_cap _ _ xy,h.red_cap _ _ xz]

theorem k4_sum {A : M} (h : Avoid A) {a c d e : V} (hac : A a c = 1) (had : A a d = 1) (hae : A a e = 1)
    (hcd : A c d = 1) (hce : A c e = 1) (hde : A d e = 1) :
    deg A a + deg A c + deg A d + deg A e ≤ 42 := by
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
  have ac := red_ne h hac; have ad := red_ne h had; have ae := red_ne h hae; have cd := red_ne h hcd; have ce := red_ne h hce; have de := red_ne h hde
  have four : (4 : ℤ) ≤ ∑ w, k4g A a c d e w := by
    have sub : ({a, c, d, e} : Finset V) ⊆ univ := subset_univ _
    have := sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => slack_pos h a c d e w)
    rw [sum_insert (by simp [ac, ad, ae]), sum_insert (by simp [cd, ce]), sum_insert (by simp [de]),
      sum_singleton, ga, gc, gd, ge] at this
    linarith
  have expand := slack_sum h a c d e
  have c1 := h.red_cap a c hac; have c2 := h.red_cap a d had; have c3 := h.red_cap a e hae
  have c4 := h.red_cap c d hcd; have c5 := h.red_cap c e hce; have c6 := h.red_cap d e hde
  omega
