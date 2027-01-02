import LeapsInBounds.Proofs.SevenCore

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/- Portions adapted from small-ramsey-lean, commit 8b95565298eb8dc503310ae7ba4ee92bc1373f85.
MIT License

Copyright (c) 2026 Mayank Kejriwal

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

The MIT licence above does not cover the third-party graph files in
witnesses/exoo and witnesses/alphaevolve; see the README.
-/

namespace GY.R37

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Notation -/

/-- The links of `q` at `p`: the neighbours of `p` (inside `S`) adjacent to `q`. -/
def link (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p q : V) : Finset V :=
  (nb G S p).filter (fun u => G.Adj q u)

omit [DecidableEq V] in
lemma mem_nb {S : Finset V} {x y : V} : y ∈ nb G S x ↔ y ∈ S ∧ G.Adj x y := by
  simp [nb]

lemma mem_nonN {S : Finset V} {x y : V} :
    y ∈ nonN G S x ↔ y ∈ S ∧ y ≠ x ∧ ¬ G.Adj x y := by
  simp [nonN]

omit [DecidableEq V] in
lemma mem_link {S : Finset V} {p q u : V} :
    u ∈ link G S p q ↔ u ∈ S ∧ G.Adj p u ∧ G.Adj q u := by
  simp [link, nb, and_assoc]

omit [DecidableEq V] in
lemma nb_indep (hT : Tri G) (S : Finset V) (p : V) :
    ∀ a ∈ nb G S p, ∀ b ∈ nb G S p, ¬ G.Adj a b :=
  fun _ ha _ hb => hT (mem_nb.1 ha).2 (mem_nb.1 hb).2

/-- Degrees inside a set split over a partition of the neighbours. -/
lemma dS_split {S A B : Finset V} {x : V} (hAB : Disjoint A B) (hA : A ⊆ S) (hB : B ⊆ S)
    (hsub : nb G S x ⊆ A ∪ B) : dS G S x = dS G A x + dS G B x := by
  have h : nb G S x = nb G A x ∪ nb G B x := by
    ext y
    simp only [mem_union, mem_nb]
    constructor
    · intro hy
      rcases mem_union.1 (hsub (mem_nb.2 hy)) with h | h
      · exact Or.inl ⟨h, hy.2⟩
      · exact Or.inr ⟨h, hy.2⟩
    · rintro (⟨h, e⟩ | ⟨h, e⟩)
      · exact ⟨hA h, e⟩
      · exact ⟨hB h, e⟩
  unfold dS
  rw [h, card_union_of_disjoint]
  exact disjoint_of_subset_left (filter_subset _ _)
    (disjoint_of_subset_right (filter_subset _ _) hAB)

omit [DecidableEq V] in
/-- Double counting of the edges between two sets. -/
lemma sum_dS_comm (A B : Finset V) : ∑ x ∈ A, dS G B x = ∑ y ∈ B, dS G A y := by
  simp only [dS, nb, card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => if_congr (G.adj_comm _ _) rfl rfl))

/-! ### Step 1: regularity, from e(3,6,17) ≥ 40 -/

/-- From `e(3,6,17) ≥ 40`: a (3,7)-graph on 23 vertices is 6-regular. -/
theorem regular (hE : LB 6 17 80) (hT : Tri G) {S : Finset V} (hS : S.card = 23)
    (hI : IndepLt G S 7) : ∀ x ∈ S, dS G S x = 6 := by
  have hrange : ∀ x ∈ S, 5 ≤ dS G S x ∧ dS G S x ≤ 6 := fun x hx =>
    deg_range (k := 6) (N := 18) (lo := 5) hT ramseyProp_3_6_18 (by omega) hS hI hx
  -- degree sum plus the number of degree-5 vertices is 6 times the size
  have hsum : ∀ T ⊆ S, ∑ x ∈ T, dS G S x + (T.filter (fun x => dS G S x = 5)).card =
      6 * T.card := by
    intro T hTS
    rw [card_filter, ← sum_add_distrib, card_eq_sum_ones, mul_sum]
    apply sum_congr rfl
    intro x hx
    have := hrange x (hTS hx)
    split_ifs with h <;> omega
  -- a vertex of degree 5 has at least a/2 + 1 neighbours of degree 5
  have key : ∀ p ∈ S, dS G S p = 5 →
      (S.filter (fun x => dS G S x = 5)).card + 2 ≤
        2 * ((nb G S p).filter (fun x => dS G S x = 5)).card := by
    intro p hp hp5
    have h17 : (nonN G S p).card = 17 := by
      have := card_nonN (G := G) hp
      omega
    have hE' := hE V G hT (nonN G S p) h17 (indepLt_nonN hp hI)
    have hid := E2_nonN hT hp
    have h1 := hsum (nb G S p) (filter_subset _ _)
    have h2 := hsum S (subset_refl _)
    have hnb : (nb G S p).card = 5 := hp5
    unfold E2 at hid hE'
    omega
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0, hx0d⟩ := hne
  have hx0' : dS G S x0 = 5 := by
    have := hrange x0 hx0
    omega
  have hk0 := key x0 hx0 hx0'
  obtain ⟨y, hy⟩ : ((nb G S x0).filter (fun x => dS G S x = 5)).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨hyN, hy5⟩ := mem_filter.1 hy
  obtain ⟨hyS, hxy⟩ := mem_nb.1 hyN
  have hky := key y hyS hy5
  have hdisj : Disjoint ((nb G S x0).filter (fun x => dS G S x = 5))
      ((nb G S y).filter (fun x => dS G S x = 5)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact hT hxy (mem_nb.1 (mem_filter.1 hz).1).2 (mem_nb.1 (mem_filter.1 hz').1).2
  have hsub : ((nb G S x0).filter (fun x => dS G S x = 5)) ∪
      ((nb G S y).filter (fun x => dS G S x = 5)) ⊆ S.filter (fun x => dS G S x = 5) := by
    intro z hz
    rw [mem_filter]
    rcases mem_union.1 hz with hz | hz
    · exact ⟨(mem_nb.1 (mem_filter.1 hz).1).1, (mem_filter.1 hz).2⟩
    · exact ⟨(mem_nb.1 (mem_filter.1 hz).1).1, (mem_filter.1 hz).2⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at this
  omega

/-! ### Step 2: every non-neighbour has one to three links -/

section Fixed

variable {S : Finset V} (hT : Tri G) (hS : S.card = 23) (hI : IndepLt G S 7)
  (hreg : ∀ x ∈ S, dS G S x = 6)
include hT hS hI hreg

omit hS in
/-- Every non-neighbour of `p` has a link (else 7 independent vertices). -/
lemma link_pos {p q : V} (hp : p ∈ S) (hq : q ∈ nonN G S p) : 1 ≤ (link G S p q).card := by
  by_contra h0
  have hemp : link G S p q = ∅ := card_eq_zero.1 (by omega)
  obtain ⟨hqS, -, hpq⟩ := mem_nonN.1 hq
  have hqn : q ∉ nb G S p := fun h => hpq (mem_nb.1 h).2
  have := hI (insert q (nb G S p)) (insert_subset hqS (filter_subset _ _))
    (R36.indep_insert (nb_indep hT S p) (fun a ha e => by
      have : a ∈ link G S p q := mem_link.2 ⟨(mem_nb.1 ha).1, (mem_nb.1 ha).2, e⟩
      rw [hemp] at this
      exact notMem_empty a this))
  rw [card_insert_of_notMem hqn] at this
  have : (nb G S p).card = 6 := hreg p hp
  omega

/-- **Lemma 4 of Graver–Yackel.** No non-neighbour has four or more links. -/
lemma link_le {p q : V} (hp : p ∈ S) (hq : q ∈ nonN G S p) : (link G S p q).card ≤ 3 := by
  obtain ⟨hqS, hqp, hpq⟩ := mem_nonN.1 hq
  have hqp' : ¬ G.Adj q p := fun e => hpq e.symm
  by_contra hgt
  push Not at hgt
  -- K1: neighbours of p or q; C: common neighbours; K2: the rest, minus p, q
  set K1 := nb G S p ∪ nb G S q with hK1
  set C := nb G S p ∩ nb G S q with hC
  set K2 := S.filter (fun x => x ≠ p ∧ x ≠ q ∧ ¬ G.Adj p x ∧ ¬ G.Adj q x) with hK2
  have mK2 : ∀ x, x ∈ K2 ↔ x ∈ S ∧ x ≠ p ∧ x ≠ q ∧ ¬ G.Adj p x ∧ ¬ G.Adj q x := by
    intro x; rw [hK2, mem_filter]
  have hCl : C.card = (link G S p q).card := by
    congr 1
    ext u
    rw [hC, mem_inter, mem_link, mem_nb, mem_nb]
    tauto
  have hp6 : (nb G S p).card = 6 := hreg p hp
  have hq6 : (nb G S q).card = 6 := hreg q hqS
  have hK1c : K1.card + C.card = 12 := by
    rw [hK1, hC, card_union_add_card_inter, hp6, hq6]
  have hK1S : K1 ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hpK1 : p ∉ K1 := by
    rw [hK1, mem_union, mem_nb, mem_nb]
    rintro (⟨-, e⟩ | ⟨-, e⟩)
    · exact G.irrefl e
    · exact hqp' e
  have hqK1 : q ∉ K1 := by
    rw [hK1, mem_union, mem_nb, mem_nb]
    rintro (⟨-, e⟩ | ⟨-, e⟩)
    · exact hpq e
    · exact G.irrefl e
  -- S is the disjoint union of K1, K2 and {p, q}
  have hcover : S = K1 ∪ (K2 ∪ {p, q}) := by
    ext x
    simp only [mem_union, mK2, hK1, mem_nb, mem_insert, mem_singleton]
    constructor
    · intro hx
      by_cases e1 : x = p
      · exact Or.inr (Or.inr (Or.inl e1))
      by_cases e2 : x = q
      · exact Or.inr (Or.inr (Or.inr e2))
      by_cases a1 : G.Adj p x
      · exact Or.inl (Or.inl ⟨hx, a1⟩)
      by_cases a2 : G.Adj q x
      · exact Or.inl (Or.inr ⟨hx, a2⟩)
      exact Or.inr (Or.inl ⟨hx, e1, e2, a1, a2⟩)
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ | rfl | rfl)
      · exact h
      · exact h
      · exact h
      · exact hp
      · exact hqS
  have hd12 : Disjoint K1 K2 := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    obtain ⟨-, -, -, a1, a2⟩ := (mK2 x).1 hx2
    rw [hK1, mem_union, mem_nb, mem_nb] at hx
    rcases hx with ⟨-, e⟩ | ⟨-, e⟩
    · exact a1 e
    · exact a2 e
  have hd2pq : Disjoint K2 {p, q} := by
    rw [Finset.disjoint_left]
    intro x hx2 hx
    obtain ⟨-, e1, e2, -, -⟩ := (mK2 x).1 hx2
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact e1 rfl
    · exact e2 rfl
  have hd1pq : Disjoint K1 {p, q} := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_insert, mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact hpK1 hx
    · exact hqK1 hx
  have hd : Disjoint K1 (K2 ∪ {p, q}) := disjoint_union_right.2 ⟨hd12, hd1pq⟩
  have hpq_ne : p ≠ q := fun e => hqp e.symm
  have hScard : S.card = K1.card + (K2.card + 2) := by
    conv_lhs => rw [hcover]
    rw [card_union_of_disjoint hd, card_union_of_disjoint hd2pq, card_pair hpq_ne]
  -- K2 has no 5 independent vertices (add p and q)
  have hI2 : IndepLt G K2 5 := by
    intro J hJ hJind
    have hqJ : q ∉ J := fun h => ((mK2 q).1 (hJ h)).2.2.1 rfl
    have hpJ : p ∉ insert q J := by
      rw [mem_insert]
      rintro (e | h)
      · exact hpq_ne e
      · exact ((mK2 p).1 (hJ h)).2.1 rfl
    have := hI (insert p (insert q J))
      (insert_subset hp (insert_subset hqS (fun x hx => ((mK2 x).1 (hJ hx)).1)))
      (R36.indep_insert
        (R36.indep_insert hJind (fun a ha => ((mK2 a).1 (hJ ha)).2.2.2.2))
        (fun a ha => by
          rw [mem_insert] at ha
          rcases ha with rfl | ha
          · exact hpq
          · exact ((mK2 a).1 (hJ ha)).2.2.2.1))
    rw [card_insert_of_notMem hpJ, card_insert_of_notMem hqJ] at this
    omega
  have hK2lt := card_lt_of_ramsey hT ramseyProp_3_5_14 hI2
  have hK2c : K2.card = 13 := by omega
  have hl4 : C.card = 4 := by omega
  -- K2 is 4-regular
  have hreg2 : ∀ x ∈ K2, dS G K2 x = 4 := by
    intro x hx
    have := deg_range (k := 4) (N := 9) (lo := 4) hT ramseyProp_3_4_9 (by omega) hK2c hI2 hx
    omega
  have hK2S : K2 ⊆ S := filter_subset _ _
  -- each vertex of K2 has exactly 2 neighbours in K1
  have h2K1 : ∀ x ∈ K2, dS G K1 x = 2 := by
    intro x hx
    obtain ⟨hxS, -, -, a1, a2⟩ := (mK2 x).1 hx
    have hsub : nb G S x ⊆ K1 ∪ K2 := by
      intro y hy
      obtain ⟨hyS, hxy⟩ := mem_nb.1 hy
      have h' : y ∈ K1 ∪ (K2 ∪ {p, q}) := hcover ▸ hyS
      rcases mem_union.1 h' with h | h
      · exact mem_union_left _ h
      rcases mem_union.1 h with h | h
      · exact mem_union_right _ h
      rw [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact absurd hxy.symm a1
      · exact absurd hxy.symm a2
    have := dS_split hd12 hK1S hK2S hsub
    rw [hreg x hxS, hreg2 x hx] at this
    omega
  -- so 26 edges between K1 and K2
  have hcross : ∑ y ∈ K1, dS G K2 y = 26 := by
    rw [← sum_dS_comm, sum_congr rfl h2K1, sum_const, hK2c, smul_eq_mul]
  -- degrees of K1 vertices split over K1, K2, {p, q}
  have hpqS : ({p, q} : Finset V) ⊆ S := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hqS
  have hsplit1 : ∀ y ∈ K1, dS G S y = dS G K1 y + (dS G K2 y + dS G {p, q} y) := by
    intro y _
    have hsub : nb G S y ⊆ K1 ∪ (K2 ∪ {p, q}) := by
      intro z hz
      rw [← hcover]
      exact (mem_nb.1 hz).1
    rw [dS_split hd hK1S (union_subset hK2S hpqS) hsub,
      dS_split (S := K2 ∪ {p, q}) hd2pq subset_union_left subset_union_right (filter_subset _ _)]
  have hK1c8 : K1.card = 8 := by omega
  have hS48 : ∑ y ∈ K1, dS G S y = 48 := by
    rw [sum_congr rfl (fun y hy => hreg y (hK1S hy)), sum_const, hK1c8, smul_eq_mul]
  -- a vertex all of whose neighbours in S lie in K1 has the same degree in K1
  have hnbK1 : ∀ z, (∀ y ∈ S, G.Adj z y → y ∈ K1) → dS G K1 z = dS G S z := by
    intro z hz
    unfold dS
    congr 1
    ext y
    rw [mem_nb, mem_nb]
    exact ⟨fun h => ⟨hK1S h.1, h.2⟩, fun h => ⟨hz y h.1 h.2, h.2⟩⟩
  have hpK1d : dS G K1 p = 6 := by
    rw [hnbK1 p (fun y hy e => mem_union_left _ (mem_nb.2 ⟨hy, e⟩))]
    exact hreg p hp
  have hqK1d : dS G K1 q = 6 := by
    rw [hnbK1 q (fun y hy e => mem_union_right _ (mem_nb.2 ⟨hy, e⟩))]
    exact hreg q hqS
  have hpq12 : ∑ y ∈ K1, dS G {p, q} y = 12 := by
    rw [sum_dS_comm, sum_pair hpq_ne, hpK1d, hqK1d]
  -- hence the degree sum inside K1 is 48 - 26 - 12 = 10
  have hin10 : ∑ y ∈ K1, dS G K1 y = 10 := by
    have := sum_congr rfl hsplit1
    rw [sum_add_distrib, sum_add_distrib, hS48, hcross, hpq12] at this
    omega
  -- but it is at most 8: common neighbours have no neighbours in K1, the others at most 2
  have hCK1 : C ⊆ K1 := inter_subset_union
  have hC0 : ∀ y ∈ C, dS G K1 y = 0 := by
    intro y hy
    rw [hC, mem_inter] at hy
    unfold dS
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hzK, hyz⟩ := mem_nb.1 hz
    rw [hK1, mem_union] at hzK
    rcases hzK with h | h
    · exact nb_indep hT S p y hy.1 z h hyz
    · exact nb_indep hT S q y hy.2 z h hyz
  have hcp : (nb G S p \ C).card = 2 := by
    have := card_sdiff_add_card_inter (nb G S p) C
    rw [inter_eq_right.2 inter_subset_left, hp6, hl4] at this
    omega
  have hcq : (nb G S q \ C).card = 2 := by
    have := card_sdiff_add_card_inter (nb G S q) C
    rw [inter_eq_right.2 inter_subset_right, hq6, hl4] at this
    omega
  have hle2 : ∀ y ∈ K1 \ C, dS G K1 y ≤ 2 := by
    intro y hy
    obtain ⟨hyK, hyC⟩ := mem_sdiff.1 hy
    rw [hK1, mem_union] at hyK
    rcases hyK with hyp | hyq
    · -- y is a neighbour of p only: its K1-neighbours are neighbours of q only
      have hyq : y ∉ nb G S q := fun h => hyC (by rw [hC]; exact mem_inter.2 ⟨hyp, h⟩)
      have : nb G K1 y ⊆ nb G S q \ C := by
        intro z hz
        obtain ⟨hzK, hyz⟩ := mem_nb.1 hz
        rw [hK1, mem_union] at hzK
        rcases hzK with h | h
        · exact absurd hyz (nb_indep hT S p y hyp z h)
        · refine mem_sdiff.2 ⟨h, fun hzC => ?_⟩
          rw [hC, mem_inter] at hzC
          exact nb_indep hT S p y hyp z hzC.1 hyz
      unfold dS
      exact (card_le_card this).trans hcq.le
    · have hyp : y ∉ nb G S p := fun h => hyC (by rw [hC]; exact mem_inter.2 ⟨h, hyq⟩)
      have : nb G K1 y ⊆ nb G S p \ C := by
        intro z hz
        obtain ⟨hzK, hyz⟩ := mem_nb.1 hz
        rw [hK1, mem_union] at hzK
        rcases hzK with h | h
        · refine mem_sdiff.2 ⟨h, fun hzC => ?_⟩
          rw [hC, mem_inter] at hzC
          exact nb_indep hT S q y hyq z hzC.2 hyz
        · exact absurd hyz (nb_indep hT S q y hyq z h)
      unfold dS
      exact (card_le_card this).trans hcp.le
  have hsplitC := sum_sdiff (f := fun y => dS G K1 y) hCK1
  rw [sum_eq_zero hC0, add_zero] at hsplitC
  have hbound : ∑ y ∈ K1 \ C, dS G K1 y ≤ ∑ _y ∈ K1 \ C, 2 := sum_le_sum hle2
  rw [sum_const, smul_eq_mul] at hbound
  have hKC : (K1 \ C).card = 4 := by
    have := card_sdiff_add_card_inter K1 C
    rw [inter_eq_right.2 hCK1] at this
    omega
  omega

omit hS hI in
/-- The neighbours of `p` send 30 edges to its non-neighbours. -/
lemma sum_link {p : V} (hp : p ∈ S) : ∑ q ∈ nonN G S p, (link G S p q).card = 30 := by
  simp only [link, card_filter]
  rw [sum_comm]
  have h5 : ∀ u ∈ nb G S p, ∑ q ∈ nonN G S p, (if G.Adj q u then 1 else 0) = 5 := by
    intro u hu
    obtain ⟨huS, hpu⟩ := mem_nb.1 hu
    rw [← card_filter]
    have : (nonN G S p).filter (fun q => G.Adj q u) = (nb G S u).erase p := by
      ext q
      rw [mem_filter, mem_nonN, mem_erase, mem_nb]
      constructor
      · rintro ⟨⟨hqS, hqp, -⟩, e⟩
        exact ⟨hqp, hqS, e.symm⟩
      · rintro ⟨hqp, hqS, e⟩
        exact ⟨⟨hqS, hqp, hT hpu.symm e⟩, e.symm⟩
    rw [this, card_erase_of_mem (mem_nb.2 ⟨hp, hpu.symm⟩)]
    have : (nb G S u).card = 6 := hreg u huS
    omega
  rw [sum_congr rfl h5, sum_const, smul_eq_mul]
  have : (nb G S p).card = 6 := hreg p hp
  omega

end Fixed
/-! ### Step 4: counting quadrilaterals -/

/-- Labelled quadrilaterals `p u q w`: `q` a non-neighbour of `p`, and `u ≠ w`
two of its links. -/
def Q4 (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (Σ _ : V, Σ _ : V, V × V) :=
  S.sigma (fun p => (nonN G S p).sigma (fun q => (link G S p q).offDiag))

lemma mem_Q4 (hT : Tri G) {S : Finset V} {x : Σ _ : V, Σ _ : V, V × V} :
    x ∈ Q4 G S ↔ x.1 ∈ S ∧ x.2.1 ∈ S ∧ x.2.2.1 ∈ S ∧ x.2.2.2 ∈ S ∧ x.2.1 ≠ x.1 ∧
      x.2.2.1 ≠ x.2.2.2 ∧ G.Adj x.1 x.2.2.1 ∧ G.Adj x.1 x.2.2.2 ∧
      G.Adj x.2.1 x.2.2.1 ∧ G.Adj x.2.1 x.2.2.2 := by
  simp only [Q4, mem_sigma, mem_nonN, mem_offDiag, mem_link]
  constructor
  · rintro ⟨hp, ⟨hq, hqp, -⟩, ⟨hu, hpu, hqu⟩, ⟨hw, hpw, hqw⟩, huw⟩
    exact ⟨hp, hq, hu, hw, hqp, huw, hpu, hpw, hqu, hqw⟩
  · rintro ⟨hp, hq, hu, hw, hqp, huw, hpu, hpw, hqu, hqw⟩
    exact ⟨hp, ⟨hq, hqp, hT hpu.symm hqu.symm⟩, ⟨hu, hpu, hqu⟩, ⟨hw, hpw, hqw⟩, huw⟩

omit [DecidableEq V] in
/-- A set closed under a fixed-point-free involution that swaps two keys has
twice as many elements as the part where the first key is smaller. -/
lemma card_halve {α : Type*} (s : Finset α) (σ : α → α) (k1 k2 : α → ℕ)
    (hσ : ∀ x ∈ s, σ x ∈ s) (hinv : ∀ x ∈ s, σ (σ x) = x) (hne : ∀ x ∈ s, k1 x ≠ k2 x)
    (h1 : ∀ x ∈ s, k1 (σ x) = k2 x) (h2 : ∀ x ∈ s, k2 (σ x) = k1 x) :
    s.card = 2 * (s.filter (fun x => k1 x < k2 x)).card := by
  have hsplit := card_filter_add_card_filter_not (s := s) (fun x => k1 x < k2 x)
  have heq : (s.filter (fun x => ¬ k1 x < k2 x)).card =
      (s.filter (fun x => k1 x < k2 x)).card := by
    apply card_nbij' σ σ
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      refine ⟨hσ x hx.1, ?_⟩
      rw [h1 x hx.1, h2 x hx.1]
      exact lt_of_le_of_ne (not_lt.1 hx.2) (hne x hx.1).symm
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      refine ⟨hσ x hx.1, ?_⟩
      rw [h1 x hx.1, h2 x hx.1]
      exact not_lt.2 hx.2.le
    · intro x hx
      rw [mem_coe, mem_filter] at hx
      exact hinv x hx.1
    · intro x hx
      rw [mem_coe, mem_filter] at hx
      exact hinv x hx.1
  omega

/-- **The number of labelled quadrilaterals is divisible by 8.** -/
theorem eight_dvd (hT : Tri G) (S : Finset V) (f : V → ℕ) (hf : Function.Injective f) :
    8 ∣ ∑ p ∈ S, ∑ q ∈ nonN G S p,
      ((link G S p q).card * (link G S p q).card - (link G S p q).card) := by
  have hcard : (Q4 G S).card = ∑ p ∈ S, ∑ q ∈ nonN G S p,
      ((link G S p q).card * (link G S p q).card - (link G S p q).card) := by
    rw [Q4, card_sigma]
    refine sum_congr rfl (fun p _ => ?_)
    rw [card_sigma]
    exact sum_congr rfl (fun q _ => offDiag_card _)
  rw [← hcard]
  -- swap p and q
  have e1 := card_halve (Q4 G S) (fun x => ⟨x.2.1, x.1, x.2.2⟩) (fun x => f x.1) (fun x => f x.2.1)
    (by
      intro x hx
      obtain ⟨hp, hq, hu, hw, hqp, huw, hpu, hpw, hqu, hqw⟩ := (mem_Q4 hT).1 hx
      exact (mem_Q4 hT).2 ⟨hq, hp, hu, hw, hqp.symm, huw, hqu, hqw, hpu, hpw⟩)
    (fun _ _ => rfl)
    (fun x hx e => ((mem_Q4 hT).1 hx).2.2.2.2.1 (hf e).symm)
    (fun _ _ => rfl) (fun _ _ => rfl)
  -- swap u and w
  set s1 := (Q4 G S).filter (fun x => f x.1 < f x.2.1) with hs1
  have e2 := card_halve s1 (fun x => ⟨x.1, x.2.1, (x.2.2.2, x.2.2.1)⟩)
    (fun x => f x.2.2.1) (fun x => f x.2.2.2)
    (by
      intro x hx
      rw [hs1, mem_filter] at hx ⊢
      obtain ⟨hp, hq, hu, hw, hqp, huw, hpu, hpw, hqu, hqw⟩ := (mem_Q4 hT).1 hx.1
      exact ⟨(mem_Q4 hT).2 ⟨hp, hq, hw, hu, hqp, huw.symm, hpw, hpu, hqw, hqu⟩, hx.2⟩)
    (fun _ _ => rfl)
    (fun x hx e => by
      rw [hs1, mem_filter] at hx
      exact ((mem_Q4 hT).1 hx.1).2.2.2.2.2.1 (hf e))
    (fun _ _ => rfl) (fun _ _ => rfl)
  -- swap the diagonals {p, q} and {u, w}
  set s2 := s1.filter (fun x => f x.2.2.1 < f x.2.2.2) with hs2
  have e3 := card_halve s2 (fun x => ⟨x.2.2.1, x.2.2.2, (x.1, x.2.1)⟩)
    (fun x => f x.1) (fun x => f x.2.2.1)
    (by
      intro x hx
      rw [hs2, hs1, mem_filter, mem_filter] at hx ⊢
      obtain ⟨⟨hx0, hpq⟩, huw'⟩ := hx
      obtain ⟨hp, hq, hu, hw, hqp, huw, hpu, hpw, hqu, hqw⟩ := (mem_Q4 hT).1 hx0
      exact ⟨⟨(mem_Q4 hT).2 ⟨hu, hw, hp, hq, huw.symm, hqp.symm, hpu.symm, hqu.symm,
        hpw.symm, hqw.symm⟩, huw'⟩, hpq⟩)
    (fun _ _ => rfl)
    (fun x hx e => by
      rw [hs2, hs1, mem_filter, mem_filter] at hx
      exact G.ne_of_adj ((mem_Q4 hT).1 hx.1.1).2.2.2.2.2.2.1 (hf e))
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [e1, e2, e3]
  exact ⟨_, by ring⟩


end GY.R37

end LeapsInBounds.Proofs.Seven
