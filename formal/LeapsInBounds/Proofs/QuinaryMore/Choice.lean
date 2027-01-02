module
public import LeapsInBounds.Proofs.QuinaryMore.Cells
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000

/-! The selected classes. Small and empty classes are allowed. -/

def Three (w : Array7) : Prop :=
  ∃ (i j k : Pos) (a b c : Sym),
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    Disjoint (cell w i a) (cell w j b) ∧
    Disjoint (cell w i a) (cell w k c) ∧
    Disjoint (cell w j b) (cell w k c) ∧
    (cell w i a).card ≤ 4 ∧ (cell w j b).card ≤ 4 ∧ (cell w k c).card ≤ 4 ∧
    (cell w i a).card + (cell w j b).card + (cell w k c).card ≤ 7

theorem fresh_pair (i j : Pos) : ∃ k : Pos, i ≠ k ∧ j ≠ k := by
  obtain ⟨k,h⟩ := fresh_pos {i,j} (lt_of_le_of_lt card_le_two (by decide))
  simp [ne_comm] at h
  exact ⟨k,h⟩

private theorem two_pairs (w : Array7) (i : Pos) (A : Edge)
    (h : ∀ j, i ≠ j → 2 ≤ (edges w A j).card) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ e ∈ edges w A j, ∃ f ∈ edges w A k, Disjoint e f := by
  by_contra! none
  obtain ⟨a,ha⟩ := fresh_pos {i} (by simp)
  obtain ⟨b,hb⟩ := fresh_pos {i,a} (lt_of_le_of_lt card_le_two (by decide))
  obtain ⟨c,hc⟩ := fresh_pos {i,a,b} (by
    have h₁ := card_insert_le i ({a,b} : Finset Pos)
    have h₂ : ({a,b} : Finset Pos).card ≤ 2 := card_le_two
    omega)
  obtain ⟨d,hd⟩ := fresh_pos {i,a,b,c} (by
    have h₁ := card_insert_le i ({a,b,c} : Finset Pos)
    have h₂ := card_insert_le a ({b,c} : Finset Pos)
    have h₃ : ({b,c} : Finset Pos).card ≤ 2 := card_le_two
    omega)
  simp only [mem_insert,mem_singleton,not_or] at ha hb hc hd
  have cr (j k : Pos) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Cross (edges w A j) (edges w A k) :=
    none j k ij ik jk
  exact four_cross (edges_matching w A a) (edges_matching w A b)
    (edges_matching w A c) (edges_matching w A d)
    (h a (Ne.symm ha)) (h b (Ne.symm hb.1)) (h c (Ne.symm hc.1)) (le_trans (by decide : 1 ≤ 2) (h d (Ne.symm hd.1)))
    (cr _ _ (Ne.symm ha) (Ne.symm hb.1) (Ne.symm hb.2))
    (cr _ _ (Ne.symm ha) (Ne.symm hc.1) (Ne.symm hc.2.1))
    (cr _ _ (Ne.symm ha) (Ne.symm hd.1) (Ne.symm hd.2.1))
    (cr _ _ (Ne.symm hb.1) (Ne.symm hc.1) (Ne.symm hc.2.2))
    (cr _ _ (Ne.symm hb.1) (Ne.symm hd.1) (Ne.symm hd.2.2.1))
    (cr _ _ (Ne.symm hc.1) (Ne.symm hd.1) (Ne.symm hd.2.2.2))


private theorem balanced (w : Array7) (h : ∀ i a, 2 ≤ (cell w i a).card) : Three w := by
  have count (i : Pos) := edge_count w i ∅ (fun a _ => h _ a)
  simp only [card_empty] at count
  by_cases enough : ∀ i, 3 ≤ (edges w ∅ i).card
  · choose M hM hs using fun i => exists_subset_card_eq (enough i)
    have sev : Seven M := ⟨fun i => (edges_matching w ∅ i).sub (hM i),hs⟩
    by_contra no
    apply rainbow sev
    intro i e he j k ij ik jk f hf g hg ds
    obtain ⟨b,hbe⟩ := avoiding_mem.mp hf
    obtain ⟨c,hce⟩ := avoiding_mem.mp hg
    obtain ⟨u,rfl,eu,_⟩ := of_edges (hM i he)
    obtain ⟨v,rfl,ev,_⟩ := of_edges (hM j b)
    obtain ⟨z,rfl,ez,_⟩ := of_edges (hM k c)
    exact no ⟨i,j,k,u,v,z,ij,ik,jk,hbe.symm,hce.symm,ds,by omega,by omega,by omega,by omega⟩
  push Not at enough
  obtain ⟨i,hi⟩ := enough
  have many (j : Pos) (_ : i ≠ j) : 2 ≤ (edges w ∅ j).card := by
    have := count j
    omega
  obtain ⟨j,k,ij,ik,jk,e,he,f,hf,hd⟩ := two_pairs w i ∅ many
  obtain ⟨b,rfl,hb,_⟩ := of_edges he
  obtain ⟨c,rfl,hc,_⟩ := of_edges hf
  obtain ⟨a,ha⟩ := spare w i (cell w j b ∪ cell w k c) ((card_union_le _ _).trans (by omega))
  have ca : (cell w i a).card ≤ 3 := by
    by_contra! large
    have ineq : 0 < (univ.filter fun u => 4 ≤ (cell w i u).card).card :=
      card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,large⟩⟩
    have := count i
    omega
  obtain ⟨d1,d2⟩ := disjoint_union_right.mp ha
  exact ⟨i,j,k,a,b,c,ij,ik,jk,d1,d2,hd,by omega,by omega,by omega,by omega⟩

theorem pick_three (w : Array7) : Three w := by
  by_cases hl : ∀ i a, 2 ≤ (cell w i a).card
  · exact balanced w hl
  push Not at hl
  obtain ⟨i,a,ha⟩ := hl
  let A := cell w i a
  have size : A.card ≤ 1 := by exact Nat.le_of_lt_succ ha
  by_cases second : ∃ j, i ≠ j ∧ ∃ b, Disjoint (cell w j b) A ∧ (cell w j b).card < 2
  · obtain ⟨j,ij,b,hd,hb⟩ := second
    have ht : (A ∪ cell w j b).card ≤ 2 := (card_union_le _ _).trans (by omega)
    obtain ⟨k,ik,jk⟩ := fresh_pair i j
    obtain ⟨c,dis,hc⟩ := spare_small w k _ ht
    obtain ⟨d1,d2⟩ := disjoint_union_left.mp dis.symm
    exact ⟨i,j,k,a,b,c,ij,ik,jk,hd.symm,d1,d2,by omega,by omega,by omega,by omega⟩
  push Not at second
  have count (j : Pos) (ij : i ≠ j) := edge_count w j A (second j ij)
  by_cases none : ∃ k, i ≠ k ∧ (edges w A k).card = 0
  · obtain ⟨k,ik,hk⟩ := none
    obtain ⟨j,ij,kj⟩ := fresh_pair i k
    obtain ⟨b,hd,hb⟩ := spare_small w j A (by omega)
    obtain ⟨c,dis⟩ := spare w k (A ∪ cell w j b) ((card_union_le _ _).trans (by omega))
    obtain ⟨d1,d2⟩ := disjoint_union_left.mp dis.symm
    have hc : (cell w k c).card ≤ 3 := by
      by_contra! large
      have ineq : 0 < (univ.filter fun u => 4 ≤ (cell w k u).card).card :=
        card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,large⟩⟩
      have := count k ik
      omega
    exact ⟨i,j,k,a,b,c,ij,ik,kj.symm,hd.symm,d1,d2,by omega,by omega,by omega,by omega⟩
  push Not at none
  by_cases sm : ∃ k, i ≠ k ∧ ∀ c, (cell w k c).card ≤ 4
  · obtain ⟨k,ik,hk⟩ := sm
    obtain ⟨j,ij,kj⟩ := fresh_pair i k
    have hc := none j ij
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (edges w A j).card by omega)
    obtain ⟨b,rfl,hb,hd⟩ := of_edges he
    have ht : (A ∪ cell w j b).card ≤ 3 := (card_union_le _ _).trans (by omega)
    obtain ⟨c,dis⟩ := spare w k _ (ht.trans (by decide : 3 ≤ 4))
    obtain ⟨d1,d2⟩ := disjoint_union_left.mp dis.symm
    exact ⟨i,j,k,a,b,c,ij,ik,kj.symm,hd.symm,d1,d2,by omega,by omega,hk _,by have := hk c;omega⟩
  push Not at sm
  have big (j : Pos) (ij : i ≠ j) : 2 ≤ (edges w A j).card := by
    obtain ⟨b,hb⟩ := sm j ij
    have nonempty : 0 < (univ.filter fun a => 4 ≤ (cell w j a).card).card :=
      card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    have extra : 0 < (univ.filter fun a => 5 ≤ (cell w j a).card).card :=
      card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    have := count j ij
    omega
  obtain ⟨j,k,ij,ik,jk,e,he,f,hf,hd⟩ := two_pairs w i A big
  obtain ⟨b,rfl,hb,d1⟩ := of_edges he
  obtain ⟨c,rfl,hc,d2⟩ := of_edges hf
  exact ⟨i,j,k,a,b,c,ij,ik,jk,d1.symm,d2.symm,hd,by omega,by omega,by omega,by omega⟩

end LeapsInBounds.Proofs.QuinaryMore
