module

public import LeapsInBounds.Statements.BookRamsey
import Mathlib.Data.Fintype.Card

/-!
# A triangle versus a book

For every `n ≥ 2`, a triangle-free graph on `2*n+3` vertices has a book of
`n` pages in its complement. We use a neighborhood argument for this known
bound. A missing edge needs a large union of neighborhoods to avoid a
complementary book. This rules out a four-cycle. Grouping the neighbors
of a vertex into two pairs then rules out degree four, and a second
application rules out degree three.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookTriangle

open LeapsInBounds.BookRamsey Finset

/-- The upper bound R(B₁, Bₙ) ≤ 2n + 3 for every n ≥ 2. -/
theorem triangle_book (n : ℕ) (hn : 2 ≤ n) : UpperBound 1 n (2 * n + 3) := by
  classical
  intro G
  by_contra! avoid
  let V := Fin (2 * n + 3)
  let N (x : V) := univ.filter fun y => G.Adj x y
  have mem {x y : V} : y ∈ N x ↔ G.Adj x y := by simp [N]
  have total (s : Finset V) : s.card ≤ 2 * n + 3 := by
    simpa [V] using card_le_univ s
  have independent {x a b : V} (ha : G.Adj x a) (hb : G.Adj x b) : ¬ G.Adj a b := by
    intro hab
    exact avoid.1 ⟨x, a, ha, {b}, by simp, by
      intro w hw
      rw [mem_singleton.mp hw]
      exact ⟨hb, hab⟩⟩
  -- Except for the two endpoints, every vertex outside the union is a blue page.
  have large {a b : V} (hne : a ≠ b) (hab : ¬ G.Adj a b) :
      n + 2 ≤ (N a ∪ N b).card := by
    by_contra! small
    let s := insert a (insert b (N a ∪ N b))
    have bound : s.card ≤ (N a ∪ N b).card + 2 := by
      have h := card_insert_le a (insert b (N a ∪ N b))
      have k := card_insert_le b (N a ∪ N b)
      dsimp [s]
      omega
    have many : n ≤ (univ \ s).card := by
      rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]
      omega
    obtain ⟨t, ht, hc⟩ := exists_subset_card_eq many
    refine avoid.2 ⟨a, b, ⟨hne, hab⟩, t, hc, ?_⟩
    intro w hw
    have h := (mem_sdiff.mp (ht hw)).2
    simp only [s, mem_insert, mem_union, mem, not_or] at h
    exact ⟨⟨Ne.symm h.1, h.2.2.1⟩, ⟨Ne.symm h.2.1, h.2.2.2⟩⟩
  have separate {a b : V} (hab : G.Adj a b) {w : V} (ha : w ∈ N a) (hb : w ∈ N b) :
      False := independent (mem.mp ha).symm (mem.mp hb).symm hab
  -- Opposite sides of a red K₂,₂ would have disjoint large unions.
  have unique {x a b w : V} (ha : G.Adj x a) (hb : G.Adj x b) (hne : a ≠ b)
      (hwa : w ∈ N a) (hwb : w ∈ N b) : w = x := by
    by_contra hw
    have h₁ := large hne (independent ha hb)
    have h₂ := large hw (independent (mem.mp hwa) ha.symm)
    have hd : Disjoint (N a ∪ N b) (N w ∪ N x) := by
      refine disjoint_left.mpr ?_
      intro z hz hz'
      rcases mem_union.mp hz with u | v <;> rcases mem_union.mp hz' with p | q
      · exact separate (mem.mp hwa) u p
      · exact separate ha.symm u q
      · exact separate (mem.mp hwb) v p
      · exact separate hb.symm v q
    have h := total ((N a ∪ N b) ∪ (N w ∪ N x))
    rw [card_union_of_disjoint hd] at h
    omega
  -- The two groups of leaves see only vertices outside N x. Their
  -- neighborhoods overlap only at x. The second group can be a singleton.
  have groups {x a b c d : V} (ha : G.Adj x a) (hb : G.Adj x b)
      (hc : G.Adj x c) (hd : G.Adj x d) (ab : a ≠ b)
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
      (N x).card + (N c ∪ N d).card ≤ n + 2 := by
    let A := N a ∪ N b
    let B := N c ∪ N d
    have outside : Disjoint (N x) (A ∪ B) := by
      refine disjoint_left.mpr ?_
      intro z hz hz'
      rcases mem_union.mp hz' with u | v
      · exact (mem_union.mp u).elim (separate ha hz) (separate hb hz)
      · exact (mem_union.mp v).elim (separate hc hz) (separate hd hz)
    have meet : A ∩ B ⊆ ({x} : Finset V) := by
      intro z hz
      apply mem_singleton.mpr
      obtain ⟨u, v⟩ := mem_inter.mp hz
      rcases mem_union.mp u with p | q <;> rcases mem_union.mp v with r | s
      · exact unique ha hc ac p r
      · exact unique ha hd ad p s
      · exact unique hb hc bc q r
      · exact unique hb hd bd q s
    have small : (A ∩ B).card ≤ 1 := by simpa using card_le_card meet
    have high : n + 2 ≤ A.card := large ab (independent ha hb)
    have h := total (N x ∪ (A ∪ B))
    rw [card_union_of_disjoint outside] at h
    have e := card_union_add_card_inter A B
    change (N x).card + B.card ≤ n + 2
    omega
  have threeBound (x : V) : (N x).card ≤ 3 := by
    by_contra! hx
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (show 1 < (N x).card by omega)
    have two : ({a, b} : Finset V).card = 2 := by simp [ab]
    obtain ⟨c, hc, h⟩ := exists_mem_notMem_of_card_lt_card (two.trans_lt (show 2 < (N x).card by omega))
    simp only [mem_insert, mem_singleton, not_or] at h
    have ax := mem.mp ha
    have bx := mem.mp hb
    have cx := mem.mp hc
    have three : ({a, b, c} : Finset V).card = 3 := by simp [ab, Ne.symm h.1, Ne.symm h.2]
    obtain ⟨d, hd, k⟩ := exists_mem_notMem_of_card_lt_card (three.trans_lt hx)
    simp only [mem_insert, mem_singleton, not_or] at k
    have hi := large k.2.2 (independent (mem.mp hd) cx)
    have lo := groups ax bx (mem.mp hd) cx ab (Ne.symm k.1) (Ne.symm h.1)
      (Ne.symm k.2.1) (Ne.symm h.2)
    omega
  have few (x : V) : (N x).card ≤ 2 := by
    by_contra! hx
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (show 1 < (N x).card by omega)
    have two : ({a, b} : Finset V).card = 2 := by simp [ab]
    obtain ⟨c, hc, h⟩ := exists_mem_notMem_of_card_lt_card (two.trans_lt hx)
    simp only [mem_insert, mem_singleton, not_or] at h
    have ax := mem.mp ha
    have bx := mem.mp hb
    have cx := mem.mp hc
    have lo₁ := groups bx cx ax ax (Ne.symm h.2) ab.symm ab.symm h.1 h.1
    have lo₂ := groups ax cx bx bx (Ne.symm h.1) ab ab h.2 h.2
    rw [union_idempotent] at lo₁ lo₂
    have high := large ab (independent ax bx)
    have hmeet : 1 ≤ (N a ∩ N b).card := card_pos.mpr
      ⟨x, mem_inter.mpr ⟨mem.mpr ax.symm, mem.mpr bx.symm⟩⟩
    have eq := card_union_add_card_inter (N a) (N b)
    have ad := threeBound a
    have bd := threeBound b
    omega
  have small (x : V) : (N x).card ≤ 1 := by
    by_contra! hx
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp hx
    have high := large ab (independent (mem.mp ha) (mem.mp hb))
    have hmeet : 1 ≤ (N a ∩ N b).card := card_pos.mpr
      ⟨x, mem_inter.mpr ⟨mem.mpr (mem.mp ha).symm, mem.mpr (mem.mp hb).symm⟩⟩
    have eq := card_union_add_card_inter (N a) (N b)
    have ad := few a
    have bd := few b
    omega
  let x : V := ⟨0, by omega⟩
  have lt : (insert x (N x)).card < (univ : Finset V).card := by
    rw [card_univ, Fintype.card_fin]
    have d := small x
    have e := card_insert_le x (N x)
    omega
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert, mem, not_or] at hy
  have hi := large (Ne.symm hy.1) hy.2
  have lo := card_union_le (N x) (N y)
  have xd := small x
  have yd := small y
  omega

theorem upper_1_2 : UpperBound 1 2 7 := triangle_book 2 (by decide)

theorem upper_1_4 : UpperBound 1 4 11 := triangle_book 4 (by decide)

theorem upper_1_5 : UpperBound 1 5 13 := triangle_book 5 (by decide)

theorem upper_1_6 : UpperBound 1 6 15 := triangle_book 6 (by decide)

theorem upper_1_7 : UpperBound 1 7 17 := triangle_book 7 (by decide)

theorem upper_1_8 : UpperBound 1 8 19 := triangle_book 8 (by decide)

theorem upper_1_9 : UpperBound 1 9 21 := triangle_book 9 (by decide)

theorem upper_1_10 : UpperBound 1 10 23 := triangle_book 10 (by decide)

theorem upper_1_11 : UpperBound 1 11 25 := triangle_book 11 (by decide)

end LeapsInBounds.Proofs.BookTriangle
