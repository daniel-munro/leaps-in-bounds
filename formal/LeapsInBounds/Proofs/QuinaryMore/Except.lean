module
public import LeapsInBounds.Proofs.QuinaryMore.Slice
public import LeapsInBounds.Proofs.QuinarySeven.Cells
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinarySeven
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000

/-! On twelve ordinary rows we can keep all agreement scores at most
one and also avoid equality with any one exceptional row. -/

theorem spare_tiny (w : Array7) (i : Pos) (A : Edge) (ha : A.card ≤ 1) :
    ∃ s, Disjoint (cell w i s) A ∧ (cell w i s).card ≤ 2 := by
  let B := univ.filter (fun s => Disjoint (cell w i s) A)
  have hb : 5 - A.card ≤ B.card := by
    have t := hit_bound w i A
    have h : B.card + (univ.filter (fun s => ¬Disjoint (cell w i s) A)).card = 5 :=
      (card_filter_add_card_filter_not (s := univ) _).trans (by simp [Sym])
    omega
  have upper : ∑ s ∈ B, (cell w i s).card ≤ 12 - A.card := by
    unfold cell
    rw [sum_card_fiberwise_eq_card_filter _ _ (fun x => w x i)]
    have s : (univ.filter fun r => w r i ∈ B) ⊆ Aᶜ := by
      intro x hx
      exact mem_compl.mpr (fun hh => disjoint_left.mp
        (mem_filter.mp (mem_filter.mp hx).2).2 (cell_mem.mpr rfl) hh)
    exact (card_le_card s).trans (by simp [card_compl,Row])
  by_contra! nogood
  have low : B.card * 3 ≤ ∑ s ∈ B, (cell w i s).card := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro s hs
    have := nogood s (mem_filter.mp hs).2
    omega
  omega

private theorem two_except (w : Array7) (i j : Pos) (s : Sym) :
    ∃ a b, Disjoint (cell w i a) (cell w j b) ∧
      (cell w i a).card + (cell w j b).card ≤ 4 ∧
      (a = s → (cell w i a).card + (cell w j b).card ≤ 3) := by
  by_cases e : ∃ a, (cell w i a).card ≤ 1
  · obtain ⟨a,ha⟩ := e
    obtain ⟨b,hd,hb⟩ := spare_tiny w j (cell w i a) (by omega)
    exact ⟨a,b,hd.symm,by omega,by omega⟩
  by_cases d : ∃ b, (cell w j b).card ≤ 1
  · obtain ⟨b,hb⟩ := d
    obtain ⟨a,hd,ha⟩ := spare_tiny w i (cell w j b) (by omega)
    exact ⟨a,b,hd,by omega,by omega⟩
  push Not at e d
  have pe := edge_count w i ∅ (fun a _ => e a)
  have pd := edge_count w j ∅ (fun b _ => d b)
  rw [card_empty] at pe pd
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((edges w ∅ i).erase (cell w i s)).card by
    by_cases m : cell w i s ∈ edges w ∅ i
    · rw [card_erase_of_mem m];omega
    · rw [erase_eq_of_notMem m];omega)
  obtain ⟨ne,hu'⟩ := mem_erase.mp hu
  obtain ⟨a,rfl,ha,_⟩ := of_edges hu'
  have := away_count (edges_matching w ∅ j) (cell w i a)
  obtain ⟨v,hv⟩ := card_pos.mp
    (show 0 < (avoiding (edges w ∅ j) (cell w i a)).card by omega)
  obtain ⟨h,ds⟩ := avoiding_mem.mp hv
  obtain ⟨b,rfl,hb,_⟩ := of_edges h
  exact ⟨a,b,ds.symm,by omega,fun e => (ne (congrArg _ e)).elim⟩

theorem three_except (f : Row → Fin 3 → Sym) (g : Fin 3 → Sym) :
    ∃ y : Fin 3 → Sym, y ≠ g ∧ ∀ r, (∑ j, if f r j = y j then 1 else 0) ≤ 1 := by
  let w : Array7 := fun r j => f r (Fin.ofNat 3 j.val)
  obtain ⟨a,b,dis,le,lt⟩ := two_except w 0 1 (g 0)
  let D := cell w 0 a ∪ cell w 1 b
  obtain ⟨c,hc,avoid⟩ : ∃ c, Disjoint (cell w 2 c) D ∧ (a = g 0 → c ≠ g 2) := by
    by_cases h : a = g 0
    · have bound := hit_bound w 2 D
      let B := univ.filter (fun s => Disjoint (cell w 2 s) D)
      have t : B.card + (univ.filter (fun s => ¬Disjoint (cell w 2 s) D)).card = 5 :=
        (card_filter_add_card_filter_not (s := univ) _).trans (by simp [Sym])
      have l : D.card ≤ 3 := (card_union_le _ _).trans (lt h)
      obtain ⟨c,hc,d,hd,ne⟩ := one_lt_card.mp (show 1 < B.card by omega)
      by_cases ec : c = g 2
      · exact ⟨d,(mem_filter.mp hd).2,fun _ => fun ed => ne (ec.trans ed.symm)⟩
      · exact ⟨c,(mem_filter.mp hc).2,fun _ => ec⟩
    · obtain ⟨c,hc⟩ := spare w 2 D ((card_union_le _ _).trans le)
      exact ⟨c,hc,fun e => False.elim (h e)⟩
  obtain ⟨e,g⟩ := disjoint_union_right.mp hc
  refine ⟨![a,b,c],fun e => avoid (congrFun e 0) (congrFun e 2),?_⟩
  intro r
  have ab : f r 0 = a → f r 1 = b → False :=
    fun ha hb => disjoint_left.mp dis (cell_mem.mpr (show w r 0 = a from ha)) (cell_mem.mpr (show w r 1 = b from hb))
  have ac : f r 0 = a → f r 2 = c → False :=
    fun ha hc => disjoint_left.mp e (cell_mem.mpr (show w r 2 = c from hc)) (cell_mem.mpr (show w r 0 = a from ha))
  have bc : f r 1 = b → f r 2 = c → False :=
    fun hb hc => disjoint_left.mp g (cell_mem.mpr (show w r 2 = c from hc)) (cell_mem.mpr (show w r 1 = b from hb))
  simp only [Fin.sum_univ_succ]
  simp
  split_ifs <;> grind

end LeapsInBounds.Proofs.QuinarySeven
namespace LeapsInBounds.Proofs.QuinaryMore
open Finset

theorem spare_except (f : Row → Fin 3 → Sym) (u : Row) :
    ∃ y : Fin 3 → Sym,
      (∀ r, r ≠ u → (∑ j, if f r j = y j then 1 else 0) ≤ 1) ∧
      (∑ j, if f u j = y j then 1 else 0) ≤ 2 := by
  obtain ⟨y,ne,h⟩ := QuinarySeven.three_except (f ∘ u.succAbove) (f u)
  refine ⟨y,?_,?_⟩
  · intro r nr
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq nr
    exact h j
  · have c : (univ.filter fun j => f u j = y j) ≠ univ := by
      intro e
      exact ne (funext fun j => ((mem_filter.mp (e.symm ▸ mem_univ j :
        j ∈ univ.filter fun j => f u j = y j)).2).symm)
    have a := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,c⟩)
    rw [sum_boole,Nat.cast_id]
    rw [card_univ,Fintype.card_fin] at a
    omega

end LeapsInBounds.Proofs.QuinaryMore
