module

public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Tactic

@[expose] public section

/-!
# The upper bound R(B₃, B₉) ≤ 25

The ordered-pair deficit and the weighted triangle bounds give 500 ordered red
triangles. This is impossible because the three positions of the least vertex
give equally many ordered triangles. The counting lemmas adapt the R(B₄, B₉) proof.
-/

namespace LeapsInBounds.Proofs.BookRamsey39

open scoped BigOperators

abbrev V := Fin 25

def deg (A : V → V → ℤ) (i : V) : ℤ :=
  ∑ j, A i j

def common (A : V → V → ℤ) (i j : V) : ℤ :=
  ∑ k, A i k * A k j

def blueAdj (A : V → V → ℤ) (i j : V) : ℤ :=
  if i = j then 0 else 1 - A i j

def dev (A : V → V → ℤ) (i : V) : ℤ :=
  deg A i - 11

def devSum (A : V → V → ℤ) : ℤ :=
  ∑ i, dev A i

def variation (A : V → V → ℤ) : ℤ :=
  ∑ i, (dev A i) ^ 2

def deficit (A : V → V → ℤ) (i j : V) : ℤ :=
  deg A i + deg A j - 15 +
    A i j * (17 - deg A i - deg A j) - common A i j +
    (if i = j then 15 - deg A i else 0)

def rowDeficit (A : V → V → ℤ) (i : V) : ℤ :=
  ∑ j, deficit A i j

/-- A symmetric loopless binary matrix whose two colors satisfy the page caps. -/
structure Avoiding (A : V → V → ℤ) : Prop where
  symm : ∀ i j, A i j = A j i
  loopless : ∀ i, A i i = 0
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  red_cap : ∀ i j, A i j = 1 → common A i j ≤ 2
  blue_cap : ∀ i j, i ≠ j → A i j = 0 → common (blueAdj A) i j ≤ 8

variable {A : V → V → ℤ}

theorem red_ne (h : Avoiding A) {i j : V} (hr : A i j = 1) : i ≠ j := by
  intro he
  subst j
  have hz := h.loopless i
  omega

theorem deficit_diag (h : Avoiding A) (i : V) : deficit A i i = 0 := by
  have hc : common A i i = deg A i := by
    unfold common deg
    apply Finset.sum_congr rfl
    intro k _
    rw [h.symm k i]
    rcases h.binary i k with hb | hb <;> simp [hb]
  unfold deficit
  rw [h.loopless i, hc, ite_eq_left rfl]
  ring

theorem red_common (h : Avoiding A) (i j : V) (hr : A i j = 1) :
    common A i j = 2 - deficit A i j := by
  unfold deficit
  rw [hr, ite_eq_right (red_ne h hr)]
  ring

theorem blue_pair_red_common (i j : V) (hne : i ≠ j) (hb : A i j = 0) :
    common A i j = 7 + dev A i + dev A j - deficit A i j := by
  unfold dev deficit
  rw [hb, ite_eq_right hne]
  ring

theorem blue_common_on_pair (h : Avoiding A) (i j : V) (hne : i ≠ j) :
    common (blueAdj A) i j = 23 - deg A i - deg A j + 2 * A i j + common A i j := by
  have hterm (k : V) : blueAdj A i k * blueAdj A k j =
      1 - A i k - A j k + A i k * A k j -
        (if k = i then 1 - A i j else 0) - (if k = j then 1 - A i j else 0) := by
    by_cases hi : k = i
    · subst k
      simp [blueAdj, hne, h.loopless, h.symm j i]
    · by_cases hj : k = j
      · subst k
        simp [blueAdj, hne, Ne.symm hne, h.loopless]
      · simp only [blueAdj, ite_eq_right (Ne.symm hi), ite_eq_right hj, ite_eq_right hi,
          h.symm k j]
        ring
  unfold common deg
  rw [show (∑ k, blueAdj A i k * blueAdj A k j) = _ from
    Finset.sum_congr rfl (fun k _ => hterm k)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp
  ring

theorem deficit_nonnegative (h : Avoiding A) (i j : V) : 0 ≤ deficit A i j := by
  by_cases he : i = j
  · subst j
    simp [deficit_diag h]
  · rcases h.binary i j with hz | ho
    · have hcap := h.blue_cap i j he hz
      rw [blue_common_on_pair h i j he, hz, blue_pair_red_common i j he hz] at hcap
      unfold dev at hcap
      linarith
    · have hcap := h.red_cap i j ho
      rw [red_common h i j ho] at hcap
      omega

theorem row_deficit_nonnegative (h : Avoiding A) (i : V) : 0 ≤ rowDeficit A i :=
  Finset.sum_nonneg (fun j _ => deficit_nonnegative h i j)

theorem common_row_sum (A : V → V → ℤ) (i : V) :
    (∑ j, common A i j) = ∑ k, A i k * deg A k := by
  unfold common deg
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem deficit_row_sum (A : V → V → ℤ) (i : V) :
    rowDeficit A i =
      41 * deg A i + (∑ j, deg A j) - 360 -
      (deg A i) ^ 2 - 2 * (∑ j, A i j * deg A j) := by
  have hs : (∑ j, A i j) = deg A i := rfl
  have hc := common_row_sum A i
  unfold rowDeficit deficit
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hs, hc]
  simp
  ring

theorem dev_sum_eq (A : V → V → ℤ) :
    devSum A = (∑ i, deg A i) - 275 := by
  unfold devSum dev
  rw [Finset.sum_sub_distrib]
  norm_num

theorem weighted_dev_sum (A : V → V → ℤ) (i : V) :
    (∑ j, A i j * dev A j) =
      (∑ j, A i j * deg A j) - 11 * deg A i := by
  unfold dev
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ j, A i j * deg A j) - deg A i * 11 = _
  ring

theorem dev_row_identity (A : V → V → ℤ) (i : V) :
    rowDeficit A i = devSum A + 3 - 3 * dev A i - (dev A i) ^ 2 -
      2 * (∑ j, A i j * dev A j) := by
  rw [deficit_row_sum, dev_sum_eq, weighted_dev_sum]
  unfold dev
  ring

theorem sum_weighted_dev (hs : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, A i j * dev A j) = 11 * devSum A + variation A := by
  calc
    (∑ i, ∑ j, A i j * dev A j) = ∑ j, deg A j * dev A j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      congr 1
      unfold deg
      exact Finset.sum_congr rfl (fun i _ => hs i j)
    _ = ∑ j, (11 * dev A j + (dev A j) ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold dev
      ring
    _ = _ := by
      simp only [devSum, variation, Finset.sum_add_distrib, Finset.mul_sum]

/-- The total vertex deficit is the ordered-pair budget. -/
theorem global_deficit_sum (hs : ∀ i j, A i j = A j i) :
    (∑ i, rowDeficit A i) = 75 - 3 * variation A := by
  rw [show (∑ i, rowDeficit A i) = _ from
    Finset.sum_congr rfl (fun i _ => dev_row_identity A i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [sum_weighted_dev hs]
  change 25 * devSum A + 25 * 3 - 3 * devSum A - variation A -
    2 * (11 * devSum A + variation A) = _
  ring

theorem sq_ge_self (z : ℤ) : z ≤ z ^ 2 := by
  by_cases hz : 0 < z
  · have h1 : 0 ≤ z - 1 := by omega
    nlinarith only [mul_nonneg hz.le h1]
  · exact (le_of_not_gt hz).trans (sq_nonneg z)

theorem sq_ge_neg (z : ℤ) : -z ≤ z ^ 2 := by
  simpa only [neg_sq] using sq_ge_self (-z)

theorem devSum_ge_neg_variation (A : V → V → ℤ) : -variation A ≤ devSum A := by
  unfold devSum variation
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum (fun i _ => by simpa using neg_le_neg (sq_ge_neg (dev A i)))

open LeapsInBounds.BookRamsey

/-- The integral adjacency matrix of a graph on the 25 vertices. -/
noncomputable def graphMatrix (G : SimpleGraph V) (i j : V) : ℤ := by
  classical
  exact if G.Adj i j then 1 else 0

@[simp] theorem graphMatrix_one_iff (G : SimpleGraph V) (i j : V) :
    graphMatrix G i j = 1 ↔ G.Adj i j := by
  classical
  by_cases ha : G.Adj i j <;> simp [graphMatrix, ha]

@[simp] theorem graphMatrix_zero_iff (G : SimpleGraph V) (i j : V) :
    graphMatrix G i j = 0 ↔ ¬G.Adj i j := by
  classical
  by_cases ha : G.Adj i j <;> simp [graphMatrix, ha]

theorem graphMatrix_symm (G : SimpleGraph V) (i j : V) :
    graphMatrix G i j = graphMatrix G j i := by
  classical
  unfold graphMatrix
  by_cases ha : G.Adj i j
  · simp [ha, G.adj_symm ha]
  · have hnot : ¬ G.Adj j i := fun hh => ha (G.adj_symm hh)
    simp [ha, hnot]

theorem graphMatrix_compl (G : SimpleGraph V) :
    blueAdj (graphMatrix G) = graphMatrix Gᶜ := by
  classical
  funext i j
  by_cases he : i = j
  · subst j
    simp [blueAdj, graphMatrix]
  · by_cases ha : G.Adj i j <;> simp [blueAdj, graphMatrix, he, ha, SimpleGraph.compl_adj]

theorem hasBook_of_common_ge {m : ℕ} (G : SimpleGraph V) (i j : V) (ha : G.Adj i j)
    (hm : (m : ℤ) ≤ common (graphMatrix G) i j) : HasBook G m := by
  classical
  let pages := Finset.univ.filter (fun k : V => G.Adj i k ∧ G.Adj j k)
  have hcount : common (graphMatrix G) i j = (pages.card : ℤ) := by
    unfold common
    calc
      (∑ k : V, graphMatrix G i k * graphMatrix G k j) =
          ∑ k : V, if G.Adj i k ∧ G.Adj j k then (1 : ℤ) else 0 := by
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
theorem avoiding_graphMatrix (G : SimpleGraph V) (hr : ¬ HasBook G 3)
    (hb : ¬ HasBook Gᶜ 9) : Avoiding (graphMatrix G) := by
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

theorem upperBound_of_no_avoiding (h : ∀ A : V → V → ℤ, ¬ Avoiding A) :
    UpperBound 3 9 25 := by
  classical
  intro G
  by_cases hr : HasBook G 3
  · exact Or.inl hr
  · right
    by_contra hb
    exact h (graphMatrix G) (avoiding_graphMatrix G hr hb)

private def redNeighbors (A : V → V → ℤ) (i : V) : Finset V :=
  Finset.univ.filter (fun j => A i j = 1)

private def blueNeighbors (A : V → V → ℤ) (i : V) : Finset V :=
  Finset.univ.filter (fun j => i ≠ j ∧ A i j = 0)

private def redCommon (A : V → V → ℤ) (i j : V) : Finset V :=
  redNeighbors A i ∩ redNeighbors A j

private def blueCommon (A : V → V → ℤ) (i j : V) : Finset V :=
  blueNeighbors A i ∩ blueNeighbors A j

@[simp] private theorem mem_redNeighbors {A : V → V → ℤ} {i j : V} :
    j ∈ redNeighbors A i ↔ A i j = 1 := by simp [redNeighbors]

@[simp] private theorem mem_blueNeighbors {A : V → V → ℤ} {i j : V} :
    j ∈ blueNeighbors A i ↔ i ≠ j ∧ A i j = 0 := by simp [blueNeighbors]

@[simp] private theorem mem_redCommon {A : V → V → ℤ} {i j k : V} :
    k ∈ redCommon A i j ↔ A i k = 1 ∧ A j k = 1 := by simp [redCommon]

@[simp] private theorem mem_blueCommon {A : V → V → ℤ} {i j k : V} :
    k ∈ blueCommon A i j ↔ (i ≠ k ∧ A i k = 0) ∧ (j ≠ k ∧ A j k = 0) := by
  simp [blueCommon]

private def ind (s : Finset V) (i : V) : ℤ := if i ∈ s then 1 else 0

private theorem sum_ind (s : Finset V) : (∑ i, ind s i) = (s.card : ℤ) := by
  unfold ind
  rw [← Finset.sum_filter]
  simp

private theorem card_redNeighbors {A : V → V → ℤ} (h : Avoiding A) (i : V) :
    ((redNeighbors A i).card : ℤ) = deg A i := by
  rw [← sum_ind, deg]
  apply Finset.sum_congr rfl
  intro j _
  rcases h.binary i j with hj | hj <;> simp [ind, hj]

private theorem card_redCommon {A : V → V → ℤ} (h : Avoiding A) (i j : V) :
    ((redCommon A i j).card : ℤ) = common A i j := by
  rw [← sum_ind, common]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.symm k j]
  rcases h.binary i k with hi | hi <;>
    rcases h.binary j k with hj | hj <;> simp [ind, hi, hj]

private theorem blueAdj_symm {A : V → V → ℤ} (h : Avoiding A) (i j : V) :
    blueAdj A i j = blueAdj A j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp [blueAdj, hij, Ne.symm hij, h.symm i j]

private theorem blueAdj_eq_ind {A : V → V → ℤ} (h : Avoiding A) (i j : V) :
    blueAdj A i j = ind (blueNeighbors A i) j := by
  by_cases hij : i = j
  · subst j
    simp [blueAdj, ind]
  · rcases h.binary i j with hj | hj <;> simp [blueAdj, ind, hij, hj]

private theorem card_blueCommon {A : V → V → ℤ} (h : Avoiding A) (i j : V) :
    ((blueCommon A i j).card : ℤ) = common (blueAdj A) i j := by
  rw [← sum_ind, common]
  apply Finset.sum_congr rfl
  intro k _
  rw [blueAdj_symm h k j, blueAdj_eq_ind h i k, blueAdj_eq_ind h j k]
  by_cases hi : k ∈ blueNeighbors A i <;> by_cases hj : k ∈ blueNeighbors A j <;>
    simp only [ind, blueCommon, Finset.mem_inter, hi, hj, true_and, false_and,
      and_false, ite_true, ite_false, zero_mul, mul_zero, one_mul]

/-- Inclusion–exclusion counts every vertex once using three red
neighborhoods and the common blue neighborhood of the triangle. -/
private theorem triangle_neighborhoods {A : V → V → ℤ} (h : Avoiding A)
    {a b c : V} (hab : A a b = 1) (hac : A a c = 1) (hbc : A b c = 1) :
    deg A a + deg A b + deg A c +
        ((redNeighbors A c ∩ redCommon A a b).card : ℤ) +
        ((blueNeighbors A c ∩ blueCommon A a b).card : ℤ) =
      25 + common A a b + common A a c + common A b c := by
  have hba := (h.symm b a).trans hab
  have hca := (h.symm c a).trans hac
  have hcb := (h.symm c b).trans hbc
  have hpoint (k : V) :
      ind (redNeighbors A a) k + ind (redNeighbors A b) k + ind (redNeighbors A c) k +
        ind (redNeighbors A c ∩ redCommon A a b) k +
        ind (blueNeighbors A c ∩ blueCommon A a b) k =
      1 + ind (redCommon A a b) k + ind (redCommon A a c) k + ind (redCommon A b c) k := by
    rcases eq_or_ne k a with rfl | ha
    · simp [ind, h.loopless, hba, hca]
    rcases eq_or_ne k b with rfl | hb
    · simp [ind, h.loopless, hab, hcb]
    rcases eq_or_ne k c with rfl | hc
    · simp [ind, h.loopless, hac, hbc]
    rcases h.binary a k with ha' | ha' <;>
      rcases h.binary b k with hb' | hb' <;>
      rcases h.binary c k with hc' | hc' <;>
      simp [ind, ha', hb', hc', Ne.symm ha, Ne.symm hb, Ne.symm hc]
  have hsum := Finset.sum_congr (show (Finset.univ : Finset V) = Finset.univ from rfl)
    (fun k _ => hpoint k)
  simp only [Finset.sum_add_distrib, sum_ind, card_redNeighbors h, card_redCommon h] at hsum
  simpa using hsum

/-- If the ends of a red edge have deviations summing to more than minus four,
its common red neighbors form a red clique. The ends and each common red
neighbor then have deviations summing to at most minus three. -/
theorem common_red_clique {A : V → V → ℤ} (h : Avoiding A) {a b : V}
    (hab : A a b = 1) (hs : -4 < dev A a + dev A b) :
    (∀ c d : V, A a c = 1 → A b c = 1 → A a d = 1 → A b d = 1 →
      c ≠ d → A c d = 1) ∧
    (∀ c : V, A a c = 1 → A b c = 1 → dev A c ≤ -3 - dev A a - dev A b) := by
  let C := redCommon A a b
  let F := blueCommon A a b
  let P : Finset V := {a, b}
  let inside (c : V) := redNeighbors A c ∩ C
  let near (c : V) := redNeighbors A c ∩ F
  have hab_ne := red_ne h hab
  have hP : P.card = 2 := Finset.card_pair hab_ne
  have hC : (C.card : ℤ) = 2 - deficit A a b :=
    (card_redCommon h a b).trans (red_common h a b hab)
  have hF : (F.card : ℤ) = 5 - dev A a - dev A b - deficit A a b := by
    dsimp [F]
    rw [card_blueCommon h, blue_common_on_pair h a b hab_ne, hab, red_common h a b hab]
    unfold dev
    omega
  have hf_disjoint : Disjoint (P ∪ C) F := by
    apply Finset.disjoint_left.mpr
    intro k hk hkF
    rcases Finset.mem_union.mp hk with hkP | hkC
    · rcases (show k = a ∨ k = b by simpa [P] using hkP) with rfl | rfl
      · simp [F] at hkF
      · simp [F] at hkF
    · have hred := (mem_redCommon.mp hkC).1
      have hblue := (mem_blueCommon.mp hkF).1.2
      omega
  have hP_near (c : V) (hc : c ∈ C) : P ⊆ redNeighbors A c := by
    obtain ⟨hac, hbc⟩ := mem_redCommon.mp hc
    intro k hk
    rcases (show k = a ∨ k = b by simpa [P] using hk) with hka | hkb
    · subst k
      exact mem_redNeighbors.mpr ((h.symm c a).trans hac)
    · subst k
      exact mem_redNeighbors.mpr ((h.symm c b).trans hbc)
  have triangle (c : V) (hc : c ∈ C) :
      dev A a + dev A b + dev A c + deficit A a b + deficit A a c + deficit A b c +
        ((inside c).card : ℤ) + ((blueNeighbors A c ∩ F).card : ℤ) = -2 := by
    obtain ⟨hac, hbc⟩ := mem_redCommon.mp hc
    have ht := triangle_neighborhoods h hab hac hbc
    rw [red_common h a b hab, red_common h a c hac, red_common h b c hbc] at ht
    change deg A a + deg A b + deg A c + ((inside c).card : ℤ) +
      ((blueNeighbors A c ∩ F).card : ℤ) = _ at ht
    unfold dev
    omega
  have near_card (c : V) (hc : c ∈ C) :
      ((near c).card : ℤ) = 7 + dev A c + deficit A a c + deficit A b c +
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
  have hP_disjoint (c d : V) : Disjoint P (near c ∩ near d) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    exact Finset.disjoint_left.mp hf_disjoint (Finset.mem_union_left C hk)
      (Finset.mem_inter.mp (Finset.mem_inter.mp hk').1).2
  have near_subset (c d : V) (hc : c ∈ C) (hd : d ∈ C) :
      P ∪ (near c ∩ near d) ⊆ redCommon A c d := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · exact Finset.mem_inter.mpr ⟨hP_near c hc hk, hP_near d hd hk⟩
    · obtain ⟨hk₁, hk₂⟩ := Finset.mem_inter.mp hk
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk₁).1, (Finset.mem_inter.mp hk₂).1⟩
  have near_inter (c d : V) :
      ((near c).card : ℤ) + ((near d).card : ℤ) - (F.card : ℤ) ≤
        ((near c ∩ near d).card : ℤ) := by
    have hu : near c ∪ near d ⊆ F := by
      intro k hk
      rcases Finset.mem_union.mp hk with hk | hk <;> exact (Finset.mem_inter.mp hk).2
    have hle := Finset.card_le_card hu
    have he := Finset.card_union_add_card_inter (near c) (near d)
    omega
  have clique (c d : V) (hc : c ∈ C) (hd : d ∈ C) (hcd : c ≠ d) : A c d = 1 := by
    rcases h.binary c d with hb | hr
    · exfalso
      -- A blue pair of pages shares the two spine endpoints and its overlap in F.
      have hcount := Finset.card_le_card (near_subset c d hc hd)
      rw [Finset.card_union_of_disjoint (hP_disjoint c d), hP] at hcount
      have hpages := card_redCommon h c d
      rw [blue_pair_red_common c d hcd hb] at hpages
      have hinter := near_inter c d
      have hf_c := near_card c hc
      have hf_d := near_card d hd
      have hdab := deficit_nonnegative h a b
      have hdac := deficit_nonnegative h a c
      have hdbc := deficit_nonnegative h b c
      have hdad := deficit_nonnegative h a d
      have hdbd := deficit_nonnegative h b d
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
  have hdbc := deficit_nonnegative h b c
  omega

private def tri (A : V → V → ℤ) (i j k : V) : ℤ :=
  A i j * A j k * A k i

private def wt (A : V → V → ℤ) (i : V) : ℤ := max 0 (-dev A i)

private theorem tri_swap (h : Avoiding A) (i j k : V) :
    tri A i j k = tri A j i k := by
  unfold tri
  rw [h.symm i j, h.symm j k, h.symm k i]
  ring

private theorem tri_last (h : Avoiding A) (i j k : V) :
    tri A i j k = tri A i k j := by
  unfold tri
  rw [h.symm i j, h.symm j k, h.symm k i]
  ring

private theorem tri_row (h : Avoiding A) (i j : V) :
    (∑ k, tri A i j k) = A i j * common A i j := by
  unfold tri common
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.symm j k, h.symm k i]
  ring

private def tripleSum (f : V → V → V → ℤ) := ∑ i, ∑ j, ∑ k, f i j k

private theorem triple_first_second (f : V → V → V → ℤ) :
    tripleSum (fun i j k => f j i k) = tripleSum f := by
  unfold tripleSum
  rw [Finset.sum_comm]

private theorem triple_second_third (f : V → V → V → ℤ) :
    tripleSum (fun i j k => f i k j) = tripleSum f := by
  unfold tripleSum
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

private theorem weighted_triangle_sum (h : Avoiding A)
    (hw : ∀ i j k, A i j = 1 → A j k = 1 → A k i = 1 →
      3 ≤ wt A i + wt A j + wt A k) :
    tripleSum (tri A) ≤ ∑ i, wt A i * (∑ j, ∑ k, tri A i j k) := by
  let f : V → V → V → ℤ := fun i j k => wt A i * tri A i j k
  let g : V → V → V → ℤ := fun i j k => wt A j * tri A i j k
  let t : V → V → V → ℤ := fun i j k => wt A k * tri A i j k
  have eqg : tripleSum g = tripleSum f := by
    refine (congrArg tripleSum (show g = (fun i j k => f j i k) from ?_)).trans
      (triple_first_second f)
    funext i j k
    dsimp [g, f]
    rw [tri_swap h i j k]
  have eqt : tripleSum t = tripleSum g := by
    refine (congrArg tripleSum (show t = (fun i j k => g i k j) from ?_)).trans
      (triple_second_third g)
    funext i j k
    dsimp [g, t]
    rw [tri_last h i j k]
  have point (i j k : V) : 3 * tri A i j k ≤ f i j k + g i j k + t i j k := by
    dsimp [f, g, t, tri]
    rcases h.binary i j with ha | ha <;> rcases h.binary j k with hb | hb <;>
      rcases h.binary k i with hc | hc <;> simp [ha, hb, hc]
    exact hw i j k ha hb hc
  have combined : 3 * tripleSum (tri A) ≤ tripleSum f + tripleSum g + tripleSum t := by
    simp only [tripleSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      Finset.sum_le_sum (fun k _ => point i j k)))
  rw [eqt, eqg] at combined
  have hf : tripleSum f = ∑ i, wt A i * (∑ j, ∑ k, tri A i j k) := by
    simp only [tripleSum, f, Finset.mul_sum]
  omega

private theorem triangle_lower (h : Avoiding A) :
    475 + variation A ≤ tripleSum (tri A) := by
  have point (i j : V) : 2 * A i j - deficit A i j ≤ ∑ k, tri A i j k := by
    rw [tri_row h]
    rcases h.binary i j with he | he
    · simpa [he] using deficit_nonnegative h i j
    · simp [he, red_common h i j he]
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => point i j))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at b
  change 2 * (∑ i, deg A i) - (∑ i, rowDeficit A i) ≤ tripleSum (tri A) at b
  rw [global_deficit_sum h.symm] at b
  have := dev_sum_eq A
  have := devSum_ge_neg_variation A
  omega

private theorem triangle_weight (h : Avoiding A) (i j k : V)
    (a : A i j = 1) (b : A j k = 1) (c : A k i = 1) :
    3 ≤ wt A i + wt A j + wt A k := by
  have a' : A j i = 1 := (h.symm j i).trans a
  have b' : A k j = 1 := (h.symm k j).trans b
  have c' : A i k = 1 := (h.symm i k).trans c
  have hsum : dev A i + dev A j + dev A k ≤ -3 := by
    by_cases hij : -4 < dev A i + dev A j
    · have := (common_red_clique h a hij).2 k c' b
      omega
    by_cases hjk : -4 < dev A j + dev A k
    · have := (common_red_clique h b hjk).2 i a' c
      omega
    by_cases hki : -4 < dev A k + dev A i
    · have := (common_red_clique h c hki).2 j b' a
      omega
    omega
  unfold wt
  have wi := le_max_right (0 : ℤ) (-dev A i)
  have wj := le_max_right (0 : ℤ) (-dev A j)
  have wk := le_max_right (0 : ℤ) (-dev A k)
  omega

private theorem weighted_degree (h : Avoiding A) (i : V) :
    wt A i * (∑ j, ∑ k, tri A i j k) ≤ 2 * max 0 (-dev A i) * (11 + dev A i) := by
  have cap : (∑ j, ∑ k, tri A i j k) ≤ 2 * deg A i := by
    unfold deg
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [tri_row h]
    rcases h.binary i j with he | he
    · simp [he]
    · simpa [he] using h.red_cap i j he
  have hw := mul_le_mul_of_nonneg_left cap (le_max_left 0 (-dev A i))
  unfold wt
  have hd : deg A i = 11 + dev A i := by unfold dev; ring
  rw [hd] at hw
  linarith only [hw]

private theorem weight_square (x : ℤ) : 2 * max 0 (-x) * (11 + x) ≤ 20 * x ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left (by omega)]
    nlinarith only [sq_nonneg x]
  · rw [max_eq_right (by omega)]
    nlinarith only [sq_ge_neg x]

/-- The deficit budget and the two triangle bounds force saturation. -/
private theorem triangle_sum_eq_500 (h : Avoiding A) : tripleSum (tri A) = 500 := by
  have hbudget : 0 ≤ ∑ i, rowDeficit A i :=
    Finset.sum_nonneg (fun i _ => row_deficit_nonnegative h i)
  rw [global_deficit_sum h.symm] at hbudget
  have hlo := triangle_lower h
  have htri := weighted_triangle_sum h (triangle_weight h)
  let w (i : V) := wt A i * (∑ j, ∑ k, tri A i j k)
  let q (i : V) := 20 * (dev A i)^2
  have hp (i : V) : w i ≤ q i := (weighted_degree h i).trans (weight_square (dev A i))
  have hhi : (∑ i, w i) ≤ 20 * variation A := by
    simp only [variation, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hp i)
  change tripleSum (tri A) ≤ ∑ i, w i at htri
  omega

/-- Each ordered triangle has exactly one least vertex, so the three positions
of that vertex partition the ordered triangles into equinumerous classes. -/
private theorem three_dvd_triangle_sum (h : Avoiding A) : (3 : ℤ) ∣ tripleSum (tri A) := by
  let f (i j k : V) := if i < j ∧ i < k then tri A i j k else 0
  let g (i j k : V) := if j < i ∧ j < k then tri A i j k else 0
  let s (i j k : V) := if k < i ∧ k < j then tri A i j k else 0
  have hg : tripleSum g = tripleSum f := by
    rw [show g = (fun i j k => f j i k) by
      funext i j k
      simp only [g, f, tri_swap h i j k]]
    exact triple_first_second f
  have hs : tripleSum s = tripleSum g := by
    rw [show s = (fun i j k => g i k j) by
      funext i j k
      simp only [s, g, tri_last h i j k]]
    exact triple_second_third g
  have hp (i j k : V) : tri A i j k = f i j k + g i j k + s i j k := by
    by_cases hij : i = j
    · subst j
      simp [f, g, s, tri, h.loopless]
    by_cases hik : i = k
    · subst k
      simp [f, g, s, tri, h.loopless]
    by_cases hjk : j = k
    · subst k
      simp [f, g, s, tri, h.loopless]
    have hmin : (i < j ∧ i < k) ∨ (j < i ∧ j < k) ∨ (k < i ∧ k < j) := by
      rcases lt_or_gt_of_ne hij with hij' | hji
      · rcases lt_or_gt_of_ne hik with hik' | hki
        · exact Or.inl ⟨hij', hik'⟩
        · exact Or.inr (Or.inr ⟨hki, hki.trans hij'⟩)
      · rcases lt_or_gt_of_ne hjk with hjk' | hkj
        · exact Or.inr (Or.inl ⟨hji, hjk'⟩)
        · exact Or.inr (Or.inr ⟨hkj.trans hji, hkj⟩)
    rcases hmin with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp [f, g, s, ha, hb, not_lt_of_gt ha, not_lt_of_gt hb]
  have hsum : tripleSum (tri A) = tripleSum f + tripleSum g + tripleSum s := by
    simp only [tripleSum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => hp i j k
  exact ⟨tripleSum f, by rw [hs, hg] at hsum; omega⟩

/-- Every red-blue coloring of the complete graph on 25 vertices contains
a red three-page book or a blue nine-page book. -/
theorem book_ramsey_3_9_upper : LeapsInBounds.BookRamsey.UpperBound 3 9 25 := by
  apply upperBound_of_no_avoiding
  intro A h
  have hdvd := three_dvd_triangle_sum h
  rw [triangle_sum_eq_500 h] at hdvd
  omega

end LeapsInBounds.Proofs.BookRamsey39

