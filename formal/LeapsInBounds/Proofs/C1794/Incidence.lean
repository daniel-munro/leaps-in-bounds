module

public import LeapsInBounds.Statements.CoveringDesign
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Double counting on the full set of seventeen points. -/
@[expose] public section

open Finset LeapsInBounds.CoveringDesign
namespace C1794

abbrev Label := Fin 17
abbrev Block := Finset Label
abbrev Design := Finset Block

def through (B : Design) (S : Block) : Design := B.filter (fun b => S ⊆ b)

abbrev degree (B : Design) (i : Label) := (through B {i}).card
abbrev mult (B : Design) (i j : Label) := (through B {i, j}).card

theorem countOn (B : Design) (V : Block) :
    (∑ i ∈ V, degree B i) = ∑ b ∈ B, (b ∩ V).card := by
  simp only [degree, through, singleton_subset_iff, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro b _
  rw [← sum_filter, filter_mem_eq_inter, inter_comm]

theorem countExtension (B : Design) (S V : Block) :
    (∑ i ∈ V, (through B (insert i S)).card) =
      ∑ b ∈ through B S, (b ∩ V).card := by
  rw [← countOn]
  refine sum_congr rfl ?_
  intro i _
  unfold degree through
  congr 1
  ext b
  simp only [mem_filter, insert_subset_iff, singleton_subset_iff]
  tauto

theorem extensionSum {B : Design} (h : IsCovering 17 9 4 B) (S : Block) :
    (∑ i ∈ univ \ S, (through B (insert i S)).card) =
      (through B S).card * (9 - S.card) := by
  rw [countExtension]
  calc
    _ = ∑ _b ∈ through B S, (9 - S.card) := by
      refine sum_congr rfl ?_
      intro b hb
      obtain ⟨hb', hs⟩ := mem_filter.mp hb
      have he : b ∩ (univ \ S) = b \ S := by ext i; simp
      rw [he, card_sdiff_of_subset hs, h.1 b hb']
    _ = _ := by simp

def AtLeast (B : Design) (a r : ℕ) : Prop :=
  ∀ S : Block, S.card = a → r ≤ (through B S).card

theorem step {B : Design} (h : IsCovering 17 9 4 B) {a r : ℕ}
    (more : AtLeast B (a+1) r) (S : Block) (hs : S.card = a) :
    (17 - a) * r ≤ (through B S).card * (9 - a) := by
  have count : (univ \ S).card = 17 - a := by
    rw [card_sdiff_of_subset (subset_univ S), hs]
    simp
  calc
    _ = ∑ _i ∈ univ \ S, r := by rw [sum_const, count]; simp
    _ ≤ ∑ i ∈ univ \ S, (through B (insert i S)).card := by
      refine sum_le_sum fun i hi => more _ ?_
      rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hs]
    _ = _ := by rw [extensionSum h, hs]

theorem quadruples {B : Design} (h : IsCovering 17 9 4 B) : AtLeast B 4 1 := by
  intro S hs
  obtain ⟨b,hb,sub⟩ := h.2 S hs
  exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, sub⟩⟩

theorem triples {B : Design} (h : IsCovering 17 9 4 B) : AtLeast B 3 3 := by
  intro S hs
  have := step (a:=3) h (quadruples h) S hs
  omega

theorem pairs {B : Design} (h : IsCovering 17 9 4 B) : AtLeast B 2 7 := by
  intro S hs
  have := step (a:=2) h (triples h) S hs
  omega

theorem points {B : Design} (h : IsCovering 17 9 4 B) : AtLeast B 1 14 := by
  intro S hs
  have := step (a:=1) h (pairs h) S hs
  omega

theorem totalDegree {B : Design} (h : IsCovering 17 9 4 B) :
    (∑ i, degree B i) = B.card * 9 := by
  rw [countOn]
  simp [sum_congr rfl (fun b hb => h.1 b hb)]

theorem lower27 : LowerBound 17 9 4 27 := by
  intro B h
  have e := step (a:=0) h (points h) ∅ rfl
  have eq : through B ∅ = B := by ext; simp [through]
  rw [eq] at e
  omega

end C1794
