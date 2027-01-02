import Mathlib.Combinatorics.Enumerative.DoubleCounting
import LeapsInBounds.Proofs.RamseySixLow
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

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

namespace LeapsInBounds.Proofs.Seven
open SimpleGraph Finset LeapsInBounds.Proofs.RamseyPoints
set_option maxHeartbeats 3600000
abbrev RamseyProp := LeapsInBounds.Ramsey.UpperBound
theorem ramseyProp_3_3_6 : RamseyProp 3 3 6 := upper_3_3
theorem ramseyProp_3_4_9 : RamseyProp 3 4 9 := upper_3_4
theorem ramseyProp_3_5_14 : RamseyProp 3 5 14 := upper_3_5
theorem ramseyProp_3_6_18 : RamseyProp 3 6 18 := upper_3_6

/-- "Not triangle-free" simply means "there is a triangle". -/
lemma exists_triangle_iff {V : Type*} {G : SimpleGraph V} :
    ¬ G.CliqueFree 3 ↔ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  classical
  unfold CliqueFree
  push Not
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
    exact ⟨a, b, c, hab, hac, hbc⟩
  · rintro ⟨a, b, c, hab, hac, hbc⟩
    exact ⟨{a, b, c}, is3Clique_iff.2 ⟨a, b, c, hab, hac, hbc, rfl⟩⟩

/-- A red clique among some of the vertices is a red clique. -/
lemma not_cliqueFree_of_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V) {k : ℕ}
    (h : ¬ (G.comap f).CliqueFree k) : ¬ G.CliqueFree k :=
  fun hG => h (hG.comap ⟨⟨(Embedding.comap f G).toHom, f.injective⟩⟩)

/-- A blue clique among some of the vertices is a blue clique. -/
lemma not_cliqueFree_compl_of_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V) {k : ℕ}
    (h : ¬ (G.comap f)ᶜ.CliqueFree k) : ¬ Gᶜ.CliqueFree k := by
  refine fun hG => h (hG.comap ⟨⟨⟨f, ?_⟩, f.injective⟩⟩)
  intro a b hab
  simpa [compl_adj] using hab

/-- The Ramsey property transfers from `Fin n` to any vertex set with at
least `n` elements. -/
lemma RamseyProp.of_card {s t n : ℕ} (h : RamseyProp s t n) {V : Type*} [Fintype V]
    (hV : n ≤ Fintype.card V) (G : SimpleGraph V) :
    ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree t := by
  obtain ⟨f⟩ : Nonempty (Fin n ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hV)
  rcases h (G.comap f) with h1 | h1
  · exact Or.inl (not_cliqueFree_of_comap f G h1)
  · exact Or.inr (not_cliqueFree_compl_of_comap f G h1)
namespace R36
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
lemma indep_insert {S : Finset V} {x : V} (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (hx : ∀ a ∈ S, ¬ G.Adj x a) : ∀ a ∈ insert x S, ∀ b ∈ insert x S, ¬ G.Adj a b := by
  intro a ha b hb
  rw [mem_insert] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [ha, hb]; exact G.irrefl
  · rw [ha]; exact hx b hb
  · rw [hb]; exact fun e => hx a ha e.symm
  · exact hS a ha b hb
end R36

namespace GY

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` has no triangle. -/
def Tri : Prop := ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj a c → ¬ G.Adj b c

/-- Every set of mutually non-adjacent vertices inside `S` has fewer than `k`
elements. -/
def IndepLt (S : Finset V) (k : ℕ) : Prop :=
  ∀ I ⊆ S, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card < k

/-- The neighbours of `x` inside `S`. -/
def nb (S : Finset V) (x : V) : Finset V := S.filter (fun y => G.Adj x y)

/-- The degree of `x` inside `S`. -/
def dS (S : Finset V) (x : V) : ℕ := (nb G S x).card

/-- Twice the number of edges inside `S` (the sum of the degrees). -/
def E2 (S : Finset V) : ℕ := ∑ x ∈ S, dS G S x

/-- The non-neighbours of `x` inside `S` (other than `x`). -/
def nonN (S : Finset V) (x : V) : Finset V := S.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)

variable {G}

/-! ### Basic facts -/

lemma filter_not_adj {S : Finset V} {x : V} (hx : x ∈ S) :
    S.filter (fun y => ¬ G.Adj x y) = insert x (nonN G S x) := by
  ext y
  simp only [mem_filter, mem_insert, nonN]
  constructor
  · rintro ⟨hy, hn⟩
    by_cases e : y = x
    · exact Or.inl e
    · exact Or.inr ⟨hy, e, hn⟩
  · rintro (e | ⟨hy, -, hn⟩)
    · rw [e]; exact ⟨hx, G.irrefl⟩
    · exact ⟨hy, hn⟩

lemma notMem_nonN (S : Finset V) (x : V) : x ∉ nonN G S x :=
  fun h => (mem_filter.1 h).2.1 rfl

lemma card_nonN {S : Finset V} {x : V} (hx : x ∈ S) :
    (nonN G S x).card + dS G S x + 1 = S.card := by
  have h1 := card_filter_add_card_filter_not (s := S) (fun y => G.Adj x y)
  rw [filter_not_adj hx, card_insert_of_notMem (notMem_nonN S x)] at h1
  unfold dS nb
  omega

lemma indepLt_nonN {S : Finset V} {x : V} {k : ℕ} (hx : x ∈ S) (hI : IndepLt G S (k + 1)) :
    IndepLt G (nonN G S x) k := by
  intro I hIS hInd
  have hxI : x ∉ I := fun h => notMem_nonN S x (hIS h)
  have := hI (insert x I)
    (insert_subset hx (hIS.trans (filter_subset _ _)))
    (R36.indep_insert hInd (fun a ha => (mem_filter.1 (hIS ha)).2.2))
  rw [card_insert_of_notMem hxI] at this
  omega

omit [DecidableEq V] in
lemma dS_le (hT : Tri G) {S : Finset V} {k : ℕ} (hI : IndepLt G S (k + 1)) (x : V) :
    dS G S x ≤ k := by
  have := hI (nb G S x) (filter_subset _ _)
    (fun a ha b hb => hT (mem_filter.1 ha).2 (mem_filter.1 hb).2)
  unfold dS
  omega

omit [DecidableRel G.Adj] in
/-- A Ramsey bound `R(3,k) ≤ N` limits the size of a (3,k)-set. -/
lemma card_lt_of_ramsey (hT : Tri G) {k N : ℕ} (hR : RamseyProp 3 k N) {S : Finset V}
    (hI : IndepLt G S k) : S.card < N := by
  by_contra hle
  let f : {x // x ∈ S} ↪ V := Function.Embedding.subtype _
  have hcard : N ≤ Fintype.card {x // x ∈ S} := by rw [Fintype.card_coe]; omega
  rcases RamseyProp.of_card hR hcard (G.comap f) with h1 | h1
  · rw [exists_triangle_iff] at h1
    obtain ⟨a, b, c, hab, hac, hbc⟩ := h1
    exact hT hab hac hbc
  · unfold CliqueFree at h1
    push Not at h1
    obtain ⟨I', hI'⟩ := h1
    have := hI (I'.map f)
      (by
        intro x hx
        obtain ⟨y, -, rfl⟩ := mem_map.1 hx
        exact y.2)
      (by
        intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
        obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
        by_cases e : a' = b'
        · rw [e] at hab; exact G.irrefl hab
        · have := hI'.isClique (mem_coe.2 ha') (mem_coe.2 hb') e
          rw [compl_adj] at this
          exact this.2 hab)
    rw [card_map, hI'.card_eq] at this
    omega

/-! ### The edge-counting identity -/

/-- **The identity at one vertex.** -/
lemma E2_nonN (hT : Tri G) {S : Finset V} {x : V} (hx : x ∈ S) :
    E2 G (nonN G S x) + 2 * ∑ u ∈ nb G S x, dS G S u = E2 G S := by
  -- (a) split the degree sum over S into: x, its neighbours, its non-neighbours
  have ha : E2 G S = dS G S x + ∑ u ∈ nb G S x, dS G S u + ∑ w ∈ nonN G S x, dS G S w := by
    have := sum_filter_add_sum_filter_not S (fun y => G.Adj x y) (fun y => dS G S y)
    rw [filter_not_adj hx, sum_insert (notMem_nonN S x)] at this
    unfold E2
    rw [← this]
    unfold nb
    omega
  -- (b) a non-neighbour w: its neighbours are either neighbours of x or not
  have hb : ∀ w ∈ nonN G S x, dS G S w =
      dS G (nonN G S x) w + ((nb G S x).filter (fun u => G.Adj w u)).card := by
    intro w hw
    obtain ⟨-, -, hxw⟩ := mem_filter.1 hw
    have := card_filter_add_card_filter_not (s := S.filter (fun y => G.Adj w y))
      (fun y => G.Adj x y)
    have e1 : (S.filter (fun y => G.Adj w y)).filter (fun y => G.Adj x y) =
        (nb G S x).filter (fun u => G.Adj w u) := by
      ext y
      simp only [mem_filter, nb]
      exact ⟨fun hh => ⟨⟨hh.1.1, hh.2⟩, hh.1.2⟩, fun hh => ⟨⟨hh.1.1, hh.2⟩, hh.1.2⟩⟩
    have e2 : (S.filter (fun y => G.Adj w y)).filter (fun y => ¬ G.Adj x y) =
        nb G (nonN G S x) w := by
      ext y
      simp only [mem_filter, nb, nonN]
      constructor
      · rintro ⟨⟨hy, hwy⟩, hxy⟩
        refine ⟨⟨hy, ?_, hxy⟩, hwy⟩
        intro e
        rw [e] at hwy
        exact hxw hwy.symm
      · rintro ⟨⟨hy, -, hxy⟩, hwy⟩
        exact ⟨⟨hy, hwy⟩, hxy⟩
    rw [e1, e2] at this
    unfold dS
    unfold nb at this ⊢
    omega
  -- (c) count the edges between neighbours and non-neighbours of x both ways
  have hc : ∑ w ∈ nonN G S x, ((nb G S x).filter (fun u => G.Adj w u)).card =
      ∑ u ∈ nb G S x, ((nonN G S x).filter (fun w => G.Adj w u)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
  -- (d) a neighbour u of x: its neighbours are x and some non-neighbours of x
  have hd : ∀ u ∈ nb G S x, dS G S u =
      1 + ((nonN G S x).filter (fun w => G.Adj w u)).card := by
    intro u hu
    obtain ⟨huS, hxu⟩ := mem_filter.1 hu
    have e : nb G S u = insert x ((nonN G S x).filter (fun w => G.Adj w u)) := by
      ext y
      simp only [mem_filter, mem_insert, nb, nonN]
      constructor
      · rintro ⟨hy, huy⟩
        by_cases e : y = x
        · exact Or.inl e
        · exact Or.inr ⟨⟨hy, e, fun hxy => hT hxu hxy huy⟩, huy.symm⟩
      · rintro (e | ⟨⟨hy, -, -⟩, hyu⟩)
        · rw [e]; exact ⟨hx, hxu.symm⟩
        · exact ⟨hy, hyu.symm⟩
    have hnot : x ∉ (nonN G S x).filter (fun w => G.Adj w u) :=
      fun h => notMem_nonN S x (mem_filter.1 h).1
    unfold dS
    rw [e, card_insert_of_notMem hnot]
    omega
  have hb' : ∑ w ∈ nonN G S x, dS G S w = E2 G (nonN G S x) +
      ∑ w ∈ nonN G S x, ((nb G S x).filter (fun u => G.Adj w u)).card := by
    rw [sum_congr rfl hb, sum_add_distrib]
    rfl
  have hd' : ∑ u ∈ nb G S x, dS G S u = (nb G S x).card +
      ∑ u ∈ nb G S x, ((nonN G S x).filter (fun w => G.Adj w u)).card := by
    rw [sum_congr rfl hd, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hx' : dS G S x = (nb G S x).card := rfl
  omega

/-- `LB k n m`: every (3,k)-set of `n` vertices has degree sum at least `m`
(that is, at least `m / 2` edges). -/
def LB (k n m : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Tri G →
    ∀ S : Finset V, S.card = n → IndepLt G S k → m ≤ E2 G S

theorem LB_zero (k n : ℕ) : LB k n 0 := fun _ _ _ _ _ _ _ _ => Nat.zero_le _

/-- Degree bounds in a (3,k+1)-set of `n` vertices, given `R(3,k) ≤ N`. -/
lemma deg_range (hT : Tri G) {k n N lo : ℕ} (hR : RamseyProp 3 k N) (hlo : lo ≤ n - N)
    {S : Finset V} (hS : S.card = n) (hI : IndepLt G S (k + 1)) {x : V} (hx : x ∈ S) :
    lo ≤ dS G S x ∧ dS G S x ≤ k := by
  have h1 := card_nonN (G := G) hx
  have h2 := card_lt_of_ramsey hT hR (indepLt_nonN hx hI)
  have h3 := dS_le hT hI x
  rw [hS] at h1
  omega

end GY
end LeapsInBounds.Proofs.Seven
