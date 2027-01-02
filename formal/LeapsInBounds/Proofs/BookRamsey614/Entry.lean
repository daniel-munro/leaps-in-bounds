module

public import LeapsInBounds.Proofs.BookRamsey614.Partial

@[expose] public section

/-!
# Admissible additions to an incomplete graph
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {B : Array2} {c g i j v b r z m : ℕ}

def Known (B : Array2) (g : ℕ) :=
  ∀ x, x < 18 → ∀ y, (rowBits g x).testBit y = true → y < 18 ∧ B x y = 1

structure Entry (c : ℕ) (B : Array2) (g i j : ℕ) : Prop where
  props : Layout c B
  known : Known B g
  ii : i < 18
  jj : j < 18
  edge : B i j = 1
  miss : (rowBits g i).testBit j = false
  other : (rowBits g j).testBit i = false

theorem Partial.entry (p : Partial B 18 i j g) (l : Layout c B)
    (ij : i < j) (jn : j < 18) (e : B i j = 1) : Entry c B g i j := by
  have hi := ij.trans jn
  refine ⟨l,fun x hx y hy => mem_adj.mp (p.read x hx y hy).1,hi,jn,e,?_,p.missing ij jn⟩
  apply Bool.eq_false_iff.mpr
  intro d
  have s := (p.read i hi j d).2
  unfold Seen at s
  omega

variable (p : Entry c B g i j)
include p

theorem Entry.swap : Entry c B g j i :=
  ⟨p.props,p.known,p.jj,p.ii,(p.props.symm j i).trans p.edge,p.other,p.miss⟩

theorem Entry.disjoint : rowBits g i &&& rowBits g j = 0 := by
  apply zero_bits
  intro u t
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ((Nat.testBit_and _ _ _).symm.trans t)
  obtain ⟨un,iu⟩ := p.known i p.ii u a
  have ju := (p.known j p.jj u b).2
  rw [p.props.tri _ _ _ p.ii p.jj un p.edge iu] at ju
  contradiction

theorem Entry.room : pc (rowBits g j) < presc c j := by
  rw [pc_eq,← p.props.degree j p.jj]
  apply card_lt_card
  constructor
  · exact fun x hx => mem_adj.mpr (p.known j p.jj x (mem_filter.mp hx).2)
  intro no
  have t := (mem_filter.mp (no (mem_adj.mpr ⟨p.ii,p.swap.edge⟩))).2
  rw [p.other] at t
  contradiction

theorem Entry.sideOK : side c g j (rowBits g i) (rowBits g j) = true := by
  by_cases u : j = centre c
  · simp [side,u]
  rw [side,Bool.or_eq_true]
  right
  apply atMostOne_of (Nat.and_le_left.trans_lt (small_row _ _)) (small_row _ _)
  intro v hv a b va ja vb jb
  rw [Nat.testBit_and,Bool.and_eq_true,exc_bit] at hv
  obtain ⟨vn,iv⟩ := p.known i p.ii _ hv.1
  have ne : v ≠ j := by
    rintro rfl
    have := hv.1; rw [p.miss] at this; contradiction
  have first : i ∈ both B v j := mem_both.mpr ⟨p.ii,(p.props.symm _ _).trans iv,p.swap.edge⟩
  have one (k) (vk : (rowBits g v).testBit k = true) (jk : (rowBits g j).testBit k = true) :
      k ∈ both B v j ∧ i ≠ k := by
    obtain ⟨n,q⟩ := p.known v vn _ vk
    refine ⟨mem_both.mpr ⟨n,q,(p.known j p.jj _ jk).2⟩,?_⟩
    rintro rfl; rw [p.other] at jk; contradiction
  obtain ⟨ka,ia⟩ := one _ va ja
  obtain ⟨kb,ib⟩ := one _ vb jb
  exact p.props.short vn p.jj ne hv.2.2 u first ka kb ia ib
end LeapsInBounds.Proofs.BookRamsey614
