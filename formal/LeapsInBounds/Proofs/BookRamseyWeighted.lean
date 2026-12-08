module

public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Tactic

@[expose] public section

/-!
# Book Ramsey upper bounds by weighted red triangles, for general page caps

A two-colouring of `K_N` with red page cap `r` and blue page cap `b` (no red `B_{r+1}`, no blue `B_{b+1}`) is
written as a symmetric 0/1 matrix `A`. The proof counts unused pages on ordered pairs (the deficits), then bounds
the number of red triangles from below by the deficit budget and from above by weights `max(0, k - d_i)` on the
vertices, where `k` is a reference degree.

* `common_red_clique`: if a red edge `ab` has `b + 5 r < d_a + d_b`, then the common red neighbours of `a` and `b`
  form a red clique and each has degree at most `N + 2 r + 1 - d_a - d_b`.
* `triangle_weight`: hence every red triangle has weight at least `w0`.
* `no_avoiding`: if one integer inequality in the degree `d` of a single vertex holds for all `d ≥ 0`
  (`hpt`, with a multiplier `p ≥ 0` for the deficit budget), no such colouring exists.

* `tight`, `tight_deficit`: the equality case, when `hpt` holds only without slack.

A cell is then a short instantiation: the numbers `N, r, b, k, w0, p` and the proof of `hpt`.

The method (deficit budget, local clique lemma, weighted triangle count) is the technique of tre1d's proofs of
`R(B_4, B_9) ≤ 27` and `R(B_3, B_9) ≤ 25` (leaps-in-bounds pull requests 220 and 223), which adapt the
`R(B_5, B_9)` formalization at <https://doi.org/10.5281/zenodo.24559340> and pull request 213. This file states
it once with the page caps, the number of vertices and the reference degree as parameters.
-/

namespace LeapsInBounds.Proofs.BookRamseyWeighted

open scoped BigOperators

variable {N : ℕ}

def deg (A : Fin N → Fin N → ℤ) (i : Fin N) : ℤ :=
  ∑ j, A i j

def common (A : Fin N → Fin N → ℤ) (i j : Fin N) : ℤ :=
  ∑ k, A i k * A k j

def blueAdj (A : Fin N → Fin N → ℤ) (i j : Fin N) : ℤ :=
  if i = j then 0 else 1 - A i j

/-- Unused pages of the ordered pair `(i, j)`: `r - common` on a red pair, `b - (blue common)` on a blue pair,
`0` on the diagonal. -/
def deficit (r b : ℤ) (A : Fin N → Fin N → ℤ) (i j : Fin N) : ℤ :=
  deg A i + deg A j - ((N : ℤ) - 2 - b) +
    A i j * (((N : ℤ) - 2 - b) + r - deg A i - deg A j) - common A i j +
    (if i = j then ((N : ℤ) - 2 - b) - deg A i else 0)

def rowDeficit (r b : ℤ) (A : Fin N → Fin N → ℤ) (i : Fin N) : ℤ :=
  ∑ j, deficit r b A i j

/-- The deficit budget of a vertex of red degree `d`: the row deficits sum to `∑ i, beta N r b (deg A i)`. -/
def beta (N : ℕ) (r b d : ℤ) : ℤ :=
  (2 * (N : ℤ) + ((N : ℤ) - 2 - b) + r - 1) * d - ((N : ℤ) - 1) * ((N : ℤ) - 2 - b) - 3 * d ^ 2

/-- A symmetric loopless binary matrix whose two colours satisfy the page caps `r` (red) and `b` (blue). -/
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

/-- The total vertex deficit is the ordered-pair budget. -/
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

/-- The integral adjacency matrix of a graph on `N` vertices. -/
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

/-- A graph avoiding the two books yields a matrix satisfying the page caps. -/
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

def blueNeighbors (A : Fin N → Fin N → ℤ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => i ≠ j ∧ A i j = 0)

def redCommon (A : Fin N → Fin N → ℤ) (i j : Fin N) : Finset (Fin N) :=
  redNeighbors A i ∩ redNeighbors A j

def blueCommon (A : Fin N → Fin N → ℤ) (i j : Fin N) : Finset (Fin N) :=
  blueNeighbors A i ∩ blueNeighbors A j

@[simp] theorem mem_redNeighbors {A : Fin N → Fin N → ℤ} {i j : Fin N} :
    j ∈ redNeighbors A i ↔ A i j = 1 := by simp [redNeighbors]

@[simp] theorem mem_blueNeighbors {A : Fin N → Fin N → ℤ} {i j : Fin N} :
    j ∈ blueNeighbors A i ↔ i ≠ j ∧ A i j = 0 := by simp [blueNeighbors]

@[simp] theorem mem_redCommon {A : Fin N → Fin N → ℤ} {i j k : Fin N} :
    k ∈ redCommon A i j ↔ A i k = 1 ∧ A j k = 1 := by simp [redCommon]

@[simp] theorem mem_blueCommon {A : Fin N → Fin N → ℤ} {i j k : Fin N} :
    k ∈ blueCommon A i j ↔ (i ≠ k ∧ A i k = 0) ∧ (j ≠ k ∧ A j k = 0) := by
  simp [blueCommon]

def ind (s : Finset (Fin N)) (i : Fin N) : ℤ := if i ∈ s then 1 else 0

theorem sum_ind (s : Finset (Fin N)) : (∑ i, ind s i) = (s.card : ℤ) := by
  unfold ind
  rw [← Finset.sum_filter]
  simp

theorem card_redNeighbors (h : Avoiding r b A) (i : Fin N) :
    ((redNeighbors A i).card : ℤ) = deg A i := by
  rw [← sum_ind, deg]
  apply Finset.sum_congr rfl
  intro j _
  rcases h.binary i j with hj | hj <;> simp [ind, hj]

theorem card_redCommon (h : Avoiding r b A) (i j : Fin N) :
    ((redCommon A i j).card : ℤ) = common A i j := by
  rw [← sum_ind, common]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.symm k j]
  rcases h.binary i k with hi | hi <;>
    rcases h.binary j k with hj | hj <;> simp [ind, hi, hj]

theorem blueAdj_symm (h : Avoiding r b A) (i j : Fin N) :
    blueAdj A i j = blueAdj A j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp [blueAdj, hij, Ne.symm hij, h.symm i j]

theorem blueAdj_eq_ind (h : Avoiding r b A) (i j : Fin N) :
    blueAdj A i j = ind (blueNeighbors A i) j := by
  by_cases hij : i = j
  · subst j
    simp [blueAdj, ind]
  · rcases h.binary i j with hj | hj <;> simp [blueAdj, ind, hij, hj]

theorem card_blueCommon (h : Avoiding r b A) (i j : Fin N) :
    ((blueCommon A i j).card : ℤ) = common (blueAdj A) i j := by
  rw [← sum_ind, common]
  apply Finset.sum_congr rfl
  intro k _
  rw [blueAdj_symm h k j, blueAdj_eq_ind h i k, blueAdj_eq_ind h j k]
  by_cases hi : k ∈ blueNeighbors A i <;> by_cases hj : k ∈ blueNeighbors A j <;>
    simp only [ind, blueCommon, Finset.mem_inter, hi, hj, true_and, false_and,
      and_false, ite_true, ite_false, zero_mul, mul_zero, one_mul]

/-- Inclusion–exclusion counts every vertex once using three red neighbourhoods and the common blue
neighbourhood of the triangle. -/
theorem triangle_neighborhoods (h : Avoiding r b A)
    {a b' c : Fin N} (hab : A a b' = 1) (hac : A a c = 1) (hbc : A b' c = 1) :
    deg A a + deg A b' + deg A c +
        ((redNeighbors A c ∩ redCommon A a b').card : ℤ) +
        ((blueNeighbors A c ∩ blueCommon A a b').card : ℤ) =
      (N : ℤ) + common A a b' + common A a c + common A b' c := by
  have hba := (h.symm b' a).trans hab
  have hca := (h.symm c a).trans hac
  have hcb := (h.symm c b').trans hbc
  have hpoint (k : Fin N) :
      ind (redNeighbors A a) k + ind (redNeighbors A b') k + ind (redNeighbors A c) k +
        ind (redNeighbors A c ∩ redCommon A a b') k +
        ind (blueNeighbors A c ∩ blueCommon A a b') k =
      1 + ind (redCommon A a b') k + ind (redCommon A a c) k + ind (redCommon A b' c) k := by
    rcases eq_or_ne k a with rfl | ha
    · simp [ind, h.loopless, hba, hca]
    rcases eq_or_ne k b' with rfl | hb
    · simp [ind, h.loopless, hab, hcb]
    rcases eq_or_ne k c with rfl | hc
    · simp [ind, h.loopless, hac, hbc]
    rcases h.binary a k with ha' | ha' <;>
      rcases h.binary b' k with hb' | hb' <;>
      rcases h.binary c k with hc' | hc' <;>
      simp [ind, ha', hb', hc', Ne.symm ha, Ne.symm hb, Ne.symm hc]
  have hsum := Finset.sum_congr (show (Finset.univ : Finset (Fin N)) = Finset.univ from rfl)
    (fun k _ => hpoint k)
  simp only [Finset.sum_add_distrib, sum_ind, card_redNeighbors h, card_redCommon h] at hsum
  simpa using hsum

/-- Common red neighbours of a red edge `ab` with `b + 5 r < d_a + d_b` form a red clique, and each has degree
at most `N + 2 r + 1 - d_a - d_b`. -/
theorem common_red_clique (h : Avoiding r b A) {a b' : Fin N}
    (hab : A a b' = 1) (hs : b + 5 * r < deg A a + deg A b') :
    (∀ c d : Fin N, A a c = 1 → A b' c = 1 → A a d = 1 → A b' d = 1 →
      c ≠ d → A c d = 1) ∧
    (∀ c : Fin N, A a c = 1 → A b' c = 1 → deg A c ≤ (N : ℤ) + 2 * r + 1 - deg A a - deg A b') := by
  let C := redCommon A a b'
  let F := blueCommon A a b'
  let P : Finset (Fin N) := {a, b'}
  let inside (c : Fin N) := redNeighbors A c ∩ C
  let near (c : Fin N) := redNeighbors A c ∩ F
  have hab_ne := red_ne h hab
  have hP : P.card = 2 := Finset.card_pair hab_ne
  have hC : (C.card : ℤ) = r - deficit r b A a b' :=
    (card_redCommon h a b').trans (red_common h a b' hab)
  have hF : (F.card : ℤ) = (N : ℤ) - deg A a - deg A b' + r - deficit r b A a b' := by
    dsimp [F]
    rw [card_blueCommon h, blue_common_on_pair h a b' hab_ne, hab, red_common h a b' hab]
    ring
  have hf_disjoint : Disjoint (P ∪ C) F := by
    apply Finset.disjoint_left.mpr
    intro k hk hkF
    rcases Finset.mem_union.mp hk with hkP | hkC
    · rcases (show k = a ∨ k = b' by simpa [P] using hkP) with rfl | rfl
      · simp [F] at hkF
      · simp [F] at hkF
    · have hred := (mem_redCommon.mp hkC).1
      have hblue := (mem_blueCommon.mp hkF).1.2
      omega
  have hP_near (c : Fin N) (hc : c ∈ C) : P ⊆ redNeighbors A c := by
    obtain ⟨hac, hbc⟩ := mem_redCommon.mp hc
    intro k hk
    rcases (show k = a ∨ k = b' by simpa [P] using hk) with hka | hkb
    · subst k
      exact mem_redNeighbors.mpr ((h.symm c a).trans hac)
    · subst k
      exact mem_redNeighbors.mpr ((h.symm c b').trans hbc)
  have triangle (c : Fin N) (hc : c ∈ C) :
      deg A a + deg A b' + deg A c + deficit r b A a b' + deficit r b A a c + deficit r b A b' c +
        ((inside c).card : ℤ) + ((blueNeighbors A c ∩ F).card : ℤ) = (N : ℤ) + 3 * r := by
    obtain ⟨hac, hbc⟩ := mem_redCommon.mp hc
    have ht := triangle_neighborhoods h hab hac hbc
    rw [red_common h a b' hab, red_common h a c hac, red_common h b' c hbc] at ht
    change deg A a + deg A b' + deg A c + ((inside c).card : ℤ) +
      ((blueNeighbors A c ∩ F).card : ℤ) = _ at ht
    omega
  have near_card (c : Fin N) (hc : c ∈ C) :
      ((near c).card : ℤ) = deg A c - 2 * r + deficit r b A a c + deficit r b A b' c +
        ((inside c).card : ℤ) := by
    have hcF : c ∉ F := fun hf => (Finset.disjoint_left.mp hf_disjoint)
      (Finset.mem_union_right P hc) hf
    have hsplit : near c ∪ (blueNeighbors A c ∩ F) = F := by
      ext k
      simp only [near, Finset.mem_union, Finset.mem_inter, mem_redNeighbors, mem_blueNeighbors]
      constructor
      · rintro (⟨_, hk⟩ | ⟨_, hk⟩) <;> exact hk
      · intro hk
        have hne : c ≠ k := fun he => hcF (he ▸ hk)
        rcases h.binary c k with hzero | hone
        · exact Or.inr ⟨⟨hne, hzero⟩, hk⟩
        · exact Or.inl ⟨hone, hk⟩
    have hdis : Disjoint (near c) (blueNeighbors A c ∩ F) := by
      apply Finset.disjoint_left.mpr
      intro k hk hk'
      have he := mem_redNeighbors.mp (Finset.mem_inter.mp hk).1
      have he' := (mem_blueNeighbors.mp (Finset.mem_inter.mp hk').1).2
      omega
    have hadd := Finset.card_union_of_disjoint hdis
    rw [hsplit] at hadd
    have ht := triangle c hc
    omega
  have hP_disjoint (c d : Fin N) : Disjoint P (near c ∩ near d) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    exact Finset.disjoint_left.mp hf_disjoint (Finset.mem_union_left C hk)
      (Finset.mem_inter.mp (Finset.mem_inter.mp hk').1).2
  have near_subset (c d : Fin N) (hc : c ∈ C) (hd : d ∈ C) :
      P ∪ (near c ∩ near d) ⊆ redCommon A c d := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · exact Finset.mem_inter.mpr ⟨hP_near c hc hk, hP_near d hd hk⟩
    · obtain ⟨hk₁, hk₂⟩ := Finset.mem_inter.mp hk
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk₁).1, (Finset.mem_inter.mp hk₂).1⟩
  have near_inter (c d : Fin N) :
      ((near c).card : ℤ) + ((near d).card : ℤ) - (F.card : ℤ) ≤
        ((near c ∩ near d).card : ℤ) := by
    have hu : near c ∪ near d ⊆ F := by
      intro k hk
      rcases Finset.mem_union.mp hk with hk | hk <;> exact (Finset.mem_inter.mp hk).2
    have hle := Finset.card_le_card hu
    have he := Finset.card_union_add_card_inter (near c) (near d)
    omega
  have clique (c d : Fin N) (hc : c ∈ C) (hd : d ∈ C) (hcd : c ≠ d) : A c d = 1 := by
    rcases h.binary c d with hb | hr
    · exfalso
      -- A blue pair of pages shares the two spine endpoints and its overlap in F.
      have hcount := Finset.card_le_card (near_subset c d hc hd)
      rw [Finset.card_union_of_disjoint (hP_disjoint c d), hP] at hcount
      have hpages := card_redCommon h c d
      rw [blue_pair_red_common r b c d hcd hb] at hpages
      have hinter := near_inter c d
      have hf_c := near_card c hc
      have hf_d := near_card d hd
      have hdab := deficit_nonnegative h a b'
      have hdac := deficit_nonnegative h a c
      have hdbc := deficit_nonnegative h b' c
      have hdad := deficit_nonnegative h a d
      have hdbd := deficit_nonnegative h b' d
      have hdcd := deficit_nonnegative h c d
      omega
    · exact hr
  refine ⟨fun c d hac hbc had hbd =>
    clique c d (mem_redCommon.mpr ⟨hac, hbc⟩) (mem_redCommon.mpr ⟨had, hbd⟩), ?_⟩
  intro c hac hbc
  have hc : c ∈ C := mem_redCommon.mpr ⟨hac, hbc⟩
  have hInside : inside c = C.erase c := by
    ext k
    simp only [inside, Finset.mem_inter, mem_redNeighbors, Finset.mem_erase]
    exact ⟨fun ⟨hck, hk⟩ => ⟨(red_ne h hck).symm, hk⟩,
      fun ⟨hne, hk⟩ => ⟨clique c k hc hk hne.symm, hk⟩⟩
  have hInsideCard := Finset.card_erase_add_one hc
  rw [← hInside] at hInsideCard
  have ht := triangle c hc
  have hdac := deficit_nonnegative h a c
  have hdbc := deficit_nonnegative h b' c
  omega

def tri (A : Fin N → Fin N → ℤ) (i j k : Fin N) : ℤ :=
  A i j * A j k * A k i

/-- The weight of a vertex: its degree shortfall below the reference degree `k`. -/
def wt (k : ℤ) (A : Fin N → Fin N → ℤ) (i : Fin N) : ℤ := max 0 (k - deg A i)

theorem tri_swap (h : Avoiding r b A) (i j k : Fin N) :
    tri A i j k = tri A j i k := by
  unfold tri
  rw [h.symm i j, h.symm j k, h.symm k i]
  ring

theorem tri_last (h : Avoiding r b A) (i j k : Fin N) :
    tri A i j k = tri A i k j := by
  unfold tri
  rw [h.symm i j, h.symm j k, h.symm k i]
  ring

theorem tri_row (h : Avoiding r b A) (i j : Fin N) :
    (∑ k, tri A i j k) = A i j * common A i j := by
  unfold tri common
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.symm j k, h.symm k i]
  ring

theorem weighted_upper (h : Avoiding r b A) (k : ℤ) (i : Fin N) :
    wt k A i * (∑ j, ∑ l, tri A i j l) ≤ wt k A i * (r * deg A i) := by
  have d : (∑ j, ∑ l, tri A i j l) ≤ r * deg A i := by
    unfold deg
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [tri_row h]
    rcases h.binary i j with he | he
    · simp [he]
    · simpa [he] using h.red_cap i j he
  exact mul_le_mul_of_nonneg_left d (le_max_left 0 _)

def tripleSum (f : Fin N → Fin N → Fin N → ℤ) := ∑ i, ∑ j, ∑ k, f i j k

theorem triple_first_second (f : Fin N → Fin N → Fin N → ℤ) :
    tripleSum (fun i j k => f j i k) = tripleSum f := by
  unfold tripleSum
  rw [Finset.sum_comm]

theorem triple_second_third (f : Fin N → Fin N → Fin N → ℤ) :
    tripleSum (fun i j k => f i k j) = tripleSum f := by
  unfold tripleSum
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

/-- If every red triangle has weight at least `w0`, the ordered red triangles are bounded by the weights. -/
theorem weighted_triangle_sum (h : Avoiding r b A) (k w0 : ℤ)
    (hw : ∀ i j l, A i j = 1 → A j l = 1 → A l i = 1 →
      w0 ≤ wt k A i + wt k A j + wt k A l) :
    w0 * tripleSum (tri A) ≤ 3 * (∑ i, wt k A i * (r * deg A i)) := by
  let f : Fin N → Fin N → Fin N → ℤ := fun i j l => wt k A i * tri A i j l
  let g : Fin N → Fin N → Fin N → ℤ := fun i j l => wt k A j * tri A i j l
  let t : Fin N → Fin N → Fin N → ℤ := fun i j l => wt k A l * tri A i j l
  have eqg : tripleSum g = tripleSum f := by
    refine (congrArg tripleSum (show g = (fun i j l => f j i l) from ?_)).trans
      (triple_first_second f)
    funext i j l
    dsimp [g, f]
    rw [tri_swap h i j l]
  have eqt : tripleSum t = tripleSum g := by
    refine (congrArg tripleSum (show t = (fun i j l => g i l j) from ?_)).trans
      (triple_second_third g)
    funext i j l
    dsimp [g, t]
    rw [tri_last h i j l]
  have point (i j l : Fin N) : w0 * tri A i j l ≤ f i j l + g i j l + t i j l := by
    dsimp [f, g, t, tri]
    rcases h.binary i j with ha | ha <;> rcases h.binary j l with hb | hb <;>
      rcases h.binary l i with hc | hc <;> simp [ha, hb, hc]
    exact hw i j l ha hb hc
  have combined : w0 * tripleSum (tri A) ≤ tripleSum f + tripleSum g + tripleSum t := by
    simp only [tripleSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      Finset.sum_le_sum (fun l _ => point i j l)))
  have upper : tripleSum f ≤ ∑ i, wt k A i * (r * deg A i) := by
    unfold tripleSum
    dsimp [f]
    simp only [← Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => weighted_upper h k i)
  rw [eqt, eqg] at combined
  linarith

/-- The ordered red triangles are at least `r` per red degree, minus the deficits. -/
theorem triangle_lower (h : Avoiding r b A) :
    r * (∑ i, deg A i) - (∑ i, rowDeficit r b A i) ≤ tripleSum (tri A) := by
  have point (i j : Fin N) : r * A i j - deficit r b A i j ≤ ∑ l, tri A i j l := by
    rw [tri_row h]
    rcases h.binary i j with he | he
    · simpa [he] using deficit_nonnegative h i j
    · simp [he, red_common h i j he]
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => point i j))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hb
  exact hb

/-- Every red triangle has weight at least `w0`, if `w0 ≤ 3 k - N - 2 r - 1` and
`2 w0 - 1 ≤ 6 k - 3 b - 15 r`. -/
theorem triangle_weight (h : Avoiding r b A) (k w0 : ℤ)
    (hcap : w0 ≤ 3 * k - (N : ℤ) - 2 * r - 1) (htau : 2 * w0 - 1 ≤ 6 * k - 3 * b - 15 * r)
    (i j l : Fin N) (hij : A i j = 1) (hjl : A j l = 1) (hli : A l i = 1) :
    w0 ≤ wt k A i + wt k A j + wt k A l := by
  have hji : A j i = 1 := (h.symm j i).trans hij
  have hlj : A l j = 1 := (h.symm l j).trans hjl
  have hil : A i l = 1 := (h.symm i l).trans hli
  unfold wt
  have wi := le_max_right (0 : ℤ) (k - deg A i)
  have wj := le_max_right (0 : ℤ) (k - deg A j)
  have wl := le_max_right (0 : ℤ) (k - deg A l)
  have fi := le_max_left (0 : ℤ) (k - deg A i)
  have fj := le_max_left (0 : ℤ) (k - deg A j)
  have fl := le_max_left (0 : ℤ) (k - deg A l)
  by_cases h1 : b + 5 * r < deg A i + deg A j
  · have := (common_red_clique h hij h1).2 l hil hjl
    omega
  by_cases h2 : b + 5 * r < deg A j + deg A l
  · have := (common_red_clique h hjl h2).2 i hji hli
    omega
  by_cases h3 : b + 5 * r < deg A l + deg A i
  · have := (common_red_clique h hli h3).2 j hlj hij
    omega
  omega

/-- **The weighted-triangle criterion.** With reference degree `k`, minimum triangle weight `w0` and budget
multiplier `p`, one inequality in the degree `d` of a single vertex excludes every colouring. -/
theorem no_avoiding (r b k w0 p : ℤ) (hN : 0 < N) (hw0 : 0 ≤ w0) (hp : 0 ≤ p)
    (hcap : w0 ≤ 3 * k - (N : ℤ) - 2 * r - 1) (htau : 2 * w0 - 1 ≤ 6 * k - 3 * b - 15 * r)
    (hpt : ∀ d : ℤ, 0 ≤ d →
      3 * (max 0 (k - d) * (r * d)) + p * beta N r b d + 1 ≤ w0 * (r * d - beta N r b d))
    (A : Fin N → Fin N → ℤ) : ¬ Avoiding r b A := by
  intro h
  have hU := weighted_triangle_sum h k w0 (triangle_weight h k w0 hcap htau)
  have hL := mul_le_mul_of_nonneg_left (triangle_lower h) hw0
  have hB : 0 ≤ ∑ i, rowDeficit r b A i :=
    Finset.sum_nonneg (fun i _ => row_deficit_nonnegative h i)
  rw [global_deficit_sum r b h.symm] at hL hB
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hpt (deg A i) (deg_nonneg h i))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hpB := mul_nonneg hp hB
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  unfold wt at hU
  linarith

/-- **The equality case.** If the single-vertex inequality holds without slack, every colouring is tight: the
budget term vanishes and the single-vertex inequality is an equality at every vertex. -/
theorem tight (r b k w0 p : ℤ) (hw0 : 0 ≤ w0) (hp : 0 ≤ p)
    (hcap : w0 ≤ 3 * k - (N : ℤ) - 2 * r - 1) (htau : 2 * w0 - 1 ≤ 6 * k - 3 * b - 15 * r)
    (hpt : ∀ d : ℤ, 0 ≤ d →
      3 * (max 0 (k - d) * (r * d)) + p * beta N r b d ≤ w0 * (r * d - beta N r b d))
    {A : Fin N → Fin N → ℤ} (h : Avoiding r b A) :
    p * (∑ i, rowDeficit r b A i) = 0 ∧
      ∀ i, 3 * (max 0 (k - deg A i) * (r * deg A i)) + p * beta N r b (deg A i) =
        w0 * (r * deg A i - beta N r b (deg A i)) := by
  have hU := weighted_triangle_sum h k w0 (triangle_weight h k w0 hcap htau)
  have hL := mul_le_mul_of_nonneg_left (triangle_lower h) hw0
  have hB : 0 ≤ ∑ i, rowDeficit r b A i :=
    Finset.sum_nonneg (fun i _ => row_deficit_nonnegative h i)
  rw [global_deficit_sum r b h.symm] at hL hB ⊢
  have hfg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      3 * (max 0 (k - deg A i) * (r * deg A i)) + p * beta N r b (deg A i) ≤
        w0 * (r * deg A i - beta N r b (deg A i)) := fun i _ => hpt (deg A i) (deg_nonneg h i)
  have hsum := Finset.sum_le_sum hfg
  have hf : (∑ i, (3 * (max 0 (k - deg A i) * (r * deg A i)) + p * beta N r b (deg A i))) =
      3 * (∑ i, max 0 (k - deg A i) * (r * deg A i)) + p * ∑ i, beta N r b (deg A i) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hg : (∑ i, w0 * (r * deg A i - beta N r b (deg A i))) =
      w0 * (r * (∑ i, deg A i) - ∑ i, beta N r b (deg A i)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpB := mul_nonneg hp hB
  unfold wt at hU
  have e1 : p * (∑ i, beta N r b (deg A i)) = 0 := by linarith
  have e2 : (∑ i, (3 * (max 0 (k - deg A i) * (r * deg A i)) + p * beta N r b (deg A i))) =
      ∑ i, w0 * (r * deg A i - beta N r b (deg A i)) := by linarith
  exact ⟨e1, fun i => (Finset.sum_eq_sum_iff_of_le hfg).mp e2 i (Finset.mem_univ i)⟩

/-- In the equality case with a positive budget multiplier, all deficits vanish: every red pair has exactly `r`
common red neighbours and every blue pair exactly `b` common blue neighbours. -/
theorem tight_deficit (r b k w0 p : ℤ) (hw0 : 0 ≤ w0) (hp : 0 < p)
    (hcap : w0 ≤ 3 * k - (N : ℤ) - 2 * r - 1) (htau : 2 * w0 - 1 ≤ 6 * k - 3 * b - 15 * r)
    (hpt : ∀ d : ℤ, 0 ≤ d →
      3 * (max 0 (k - d) * (r * d)) + p * beta N r b d ≤ w0 * (r * d - beta N r b d))
    {A : Fin N → Fin N → ℤ} (h : Avoiding r b A) (i j : Fin N) : deficit r b A i j = 0 := by
  have h0 := (tight r b k w0 p hw0 hp.le hcap htau hpt h).1
  have hs : (∑ i, rowDeficit r b A i) = 0 := by
    rcases mul_eq_zero.mp h0 with hz | hz
    · omega
    · exact hz
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => row_deficit_nonnegative h i)).mp hs i
    (Finset.mem_univ i)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => deficit_nonnegative h i j)).mp hrow j
    (Finset.mem_univ j)

end LeapsInBounds.Proofs.BookRamseyWeighted
