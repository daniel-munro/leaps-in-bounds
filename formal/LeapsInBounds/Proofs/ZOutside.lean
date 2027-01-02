import LeapsInBounds.Proofs.ZPanel

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}

/-- Fifteen traces on an eight-set, with every pair covering four points. -/
theorem traces8 (rows : R.card = 15) (span : P.card = 8)
    (sub : ∀ x ∈ R, p x ⊆ P)
    (join : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → 4 ≤ (p x ∪ p y).card) :
    41 ≤ ∑ x ∈ R, (p x).card := by
  by_cases small : ∃ x ∈ R, (p x).card ≤ 1
  · obtain ⟨x,hx,h⟩ := small
    have e : ∀ y ∈ R.erase x, 3 ≤ (p y).card := by
      intro y hy
      obtain ⟨ne,ry⟩ := mem_erase.mp hy
      have := join y ry x hx ne
      have := card_union_le (p y) (p x)
      omega
    have f := sum_le_sum e
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hx,rows] at f
    have := sum_erase_add R (fun i => (p i).card) hx
    omega
  push Not at small
  let Y := R.filter fun x => (p x).card = 2
  have d : (Y : Set I).PairwiseDisjoint p := by
    intro x hx y hy ne
    obtain ⟨x1,x2⟩ := mem_filter.mp hx
    obtain ⟨y1,y2⟩ := mem_filter.mp hy
    have := join x x1 y y1 ne
    have := card_union_add_card_inter (p x) (p y)
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have u := card_le_card (biUnion_subset.mpr (show ∀ x ∈ Y, p x ⊆ P from
    fun x hx => sub x (mem_filter.mp hx).1))
  rw [card_biUnion d,sum_const_nat (m:=2) (fun _ h => (mem_filter.mp h).2),span] at u
  have h : ∀ x ∈ R, 3 ≤ (p x).card + (if (p x).card = 2 then 1 else 0) := by
    intro x hx
    have := small x hx
    split <;> omega
  have f := sum_le_sum h
  rw [sum_const,Nat.nsmul_eq_mul,rows,sum_add_distrib,sum_boole] at f
  simp only [Nat.cast_id] at f
  omega

theorem at_most_triples
    (join : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → 5 ≤ (p x ∪ p y).card)
    (Q : F) (small : ∀ x ∈ R, (p x).card = 3 → p x ⊆ Q) :
    (R.filter fun x => (p x).card = 3).card * 3 ≤ Q.card.choose 2 := by
  let Y := R.filter fun x => (p x).card = 3
  let parts (x : I) := (p x).powersetCard 2
  have d : (Y : Set I).PairwiseDisjoint parts := by
    intro x hx y hy ne
    obtain ⟨x1,x2⟩ := mem_filter.mp hx
    obtain ⟨y1,y2⟩ := mem_filter.mp hy
    apply disjoint_left.mpr
    intro A ax ay
    obtain ⟨h,e⟩ := mem_powersetCard.mp ax
    have t := card_le_card (subset_inter h (mem_powersetCard.mp ay).1)
    have := join x x1 y y1 ne
    have := card_union_add_card_inter (p x) (p y)
    omega
  have inside : ∀ x ∈ Y, parts x ⊆ Q.powersetCard 2 := by
    intro x hx
    obtain ⟨rx,len⟩ := mem_filter.mp hx
    exact powersetCard_mono (small x rx len)
  have u := card_le_card (biUnion_subset.mpr inside)
  have len : ∀ x ∈ Y, (parts x).card = 3 := by
    intro x hx
    dsimp [parts]
    rw [card_powersetCard,(mem_filter.mp hx).2]
    decide
  rw [card_biUnion d,sum_const_nat len,card_powersetCard] at u
  exact u

/-- On nine points every two traces cover at least five. The triples pack pairs. -/
theorem traces9 (rows : R.card = 15) (span : P.card = 9)
    (sub : ∀ x ∈ R, p x ⊆ P)
    (join : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → 5 ≤ (p x ∪ p y).card) :
    48 ≤ ∑ x ∈ R, (p x).card := by
  by_cases small : ∃ x ∈ R, (p x).card ≤ 2
  · obtain ⟨x,hx,h⟩ := small
    have len (y : I) (hy : y ∈ R.erase x) : 5 ≤ (p y ∪ p x).card := by
      obtain ⟨ne,ry⟩ := mem_erase.mp hy
      exact join y ry x hx ne
    have e := sum_erase_add R (fun i => (p i).card) hx
    by_cases tiny : (p x).card ≤ 1
    · have b : ∀ y ∈ R.erase x, 4 ≤ (p y).card := by
        intro y hy
        have := (len y hy).trans (card_union_le _ _)
        omega
      have u := sum_le_sum b
      rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hx,rows] at u
      omega
    have avoid : ∀ y ∈ R.erase x, (p y).card = 3 → p y ⊆ P \ p x := by
      intro y hy eq
      have := len y hy
      have := card_union_add_card_inter (p y) (p x)
      have none : (p y ∩ p x).card = 0 := by omega
      intro z hz
      exact mem_sdiff.mpr ⟨sub y (mem_erase.mp hy).2 hz,
        fun he => (notMem_empty z) (card_eq_zero.mp none ▸ mem_inter.mpr ⟨hz,he⟩)⟩
    have lim := at_most_triples (R:=R.erase x) (p:=p)
      (fun y hy z hz => join y (mem_erase.mp hy).2 z (mem_erase.mp hz).2) _ avoid
    rw [card_sdiff_of_subset (sub x hx),span,show (p x).card = 2 by omega] at lim
    norm_num [Nat.choose] at lim
    have b : ∀ y ∈ R.erase x, 4 ≤ (p y).card + (if (p y).card = 3 then 1 else 0) := by
      intro y hy
      have := (len y hy).trans (card_union_le _ _)
      split <;> omega
    have u := sum_le_sum b
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hx,rows,sum_add_distrib,sum_boole] at u
    simp only [Nat.cast_id] at u
    omega
  push Not at small
  have lim := at_most_triples join P (fun x hx _ => sub x hx)
  rw [span] at lim
  norm_num [Nat.choose] at lim
  have b : ∀ y ∈ R, 4 ≤ (p y).card + (if (p y).card = 3 then 1 else 0) := by
    intro y hy
    have := small y hy
    split <;> omega
  have u := sum_le_sum b
  rw [sum_const,Nat.nsmul_eq_mul,rows,sum_add_distrib,sum_boole] at u
  simp only [Nat.cast_id] at u
  omega

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
