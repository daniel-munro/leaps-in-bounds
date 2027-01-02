module
public import LeapsInBounds.Proofs.QuinaryMore.Rainbow
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 4200000

/-!
Each coordinate of a quinary code partitions its thirteen labelled rows
into five symbol classes. Select three classes in different coordinates
that are disjoint, have sizes at most four, and use at most seven rows.
-/

abbrev Sym := Fin 5
abbrev Array7 := Row → Pos → Sym
def cell (w : Array7) (i : Pos) (a : Sym) := univ.filter (fun r => w r i = a)

@[simp] theorem cell_mem {w : Array7} {i : Pos} {a : Sym} {r : Row} :
    r ∈ cell w i a ↔ w r i = a := by simp [cell]

theorem cell_sum (w : Array7) (i : Pos) : ∑ a, (cell w i a).card = 13 := by
  unfold cell
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun x => w x i)]
  simp [Row]

theorem cell_disjoint (w : Array7) (i : Pos) {a b : Sym} (ne : a ≠ b) :
    Disjoint (cell w i a) (cell w i b) :=
  disjoint_left.mpr fun _ x y => ne ((cell_mem.mp x).symm.trans (cell_mem.mp y))

def pairSymbols (w : Array7) (A : Edge) (i : Pos) : Finset Sym :=
  univ.filter fun a => (cell w i a).card = 2 ∧ Disjoint (cell w i a) A
def edges (w : Array7) (A : Edge) (i : Pos) : Family :=
  (pairSymbols w A i).image (cell w i)

theorem of_edges {w : Array7} {A E : Edge} {i : Pos} (h : E ∈ edges w A i) :
    ∃ a : Sym, E = cell w i a ∧ E.card = 2 ∧ Disjoint E A := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  exact ⟨a,rfl,(mem_filter.mp ha).2⟩

theorem edges_matching (w : Array7) (A : Edge) (i : Pos) : Matching (edges w A i) := by
  constructor
  · intro e he
    obtain ⟨_,_,h,_⟩ := of_edges he
    exact h
  · intro e he f hf ne
    obtain ⟨a,rfl,_⟩ := of_edges he
    obtain ⟨b,rfl,_⟩ := of_edges hf
    exact cell_disjoint w i (fun eq => ne (congrArg _ eq))

theorem edges_card (w : Array7) (A : Edge) (i : Pos) :
    (edges w A i).card = (pairSymbols w A i).card := by
  refine card_image_iff.mpr ?_
  intro a ha b _ eq
  have sz := (mem_filter.mp (show a ∈ pairSymbols w A i from ha)).2.1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (cell w i a).card by omega)
  exact (cell_mem.mp hx).symm.trans (cell_mem.mp (eq ▸ hx : x ∈ cell w i b))

theorem hit_bound (w : Array7) (i : Pos) (A : Edge) :
    (univ.filter (fun s => ¬Disjoint (cell w i s) A)).card ≤ A.card := by
  refine (card_le_card (t := A.image (fun r => w r i)) ?_).trans card_image_le
  intro s hs
  obtain ⟨x,hx,hA⟩ := not_disjoint_iff.mp (mem_filter.mp hs).2
  exact mem_image.mpr ⟨x,hA,cell_mem.mp hx⟩

theorem spare (w : Array7) (i : Pos) (A : Edge) (ha : A.card ≤ 4) :
    ∃ s, Disjoint (cell w i s) A := by
  by_contra! none
  have t := hit_bound w i A
  rw [filter_eq_self.mpr (fun s _ => none s),card_univ,Fintype.card_fin] at t
  omega

theorem spare_small (w : Array7) (i : Pos) (A : Edge) (ha : A.card ≤ 2) :
    ∃ s, Disjoint (cell w i s) A ∧ (cell w i s).card ≤ 3 := by
  let B := univ.filter (fun s => Disjoint (cell w i s) A)
  have hb : 5 - A.card ≤ B.card := by
    have t := hit_bound w i A
    have h : B.card + (univ.filter (fun s => ¬Disjoint (cell w i s) A)).card = 5 :=
      (card_filter_add_card_filter_not (s := univ) _).trans (by simp [Sym])
    omega
  have upper : ∑ s ∈ B, (cell w i s).card ≤ 13 - A.card := by
    unfold cell
    rw [sum_card_fiberwise_eq_card_filter _ _ (fun x => w x i)]
    have s : (univ.filter fun r => w r i ∈ B) ⊆ Aᶜ := by
      intro x hx
      exact mem_compl.mpr (fun hh => disjoint_left.mp
        (mem_filter.mp (mem_filter.mp hx).2).2 (cell_mem.mpr rfl) hh)
    exact (card_le_card s).trans (by simp [card_compl,Row])
  by_contra! nogood
  have low : B.card * 4 ≤ ∑ s ∈ B, (cell w i s).card := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro s hs
    have := nogood s (mem_filter.mp hs).2
    omega
  omega

theorem edge_count (w : Array7) (i : Pos) (A : Edge)
    (h : ∀ a, Disjoint (cell w i a) A → 2 ≤ (cell w i a).card) :
    2 + (univ.filter fun a => 4 ≤ (cell w i a).card).card +
      (univ.filter fun a => 5 ≤ (cell w i a).card).card ≤ (edges w A i).card + 2*A.card := by
  have localBound (a : Sym) :
      3 + (if 4 ≤ (cell w i a).card then 1 else 0) + (if 5 ≤ (cell w i a).card then 1 else 0) ≤
        (cell w i a).card + (if (cell w i a).card = 2 ∧ Disjoint (cell w i a) A then 1 else 0) +
          (if ¬Disjoint (cell w i a) A then 2 else 0) := by
    by_cases hd : Disjoint (cell w i a) A
    · have := h a hd
      simp [hd]
      split_ifs <;> omega
    · obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp hd
      have := card_pos.mpr (show (cell w i a).Nonempty from ⟨x,hx⟩)
      simp [hd]
      split_ifs <;> omega
  have s := sum_le_sum (s := univ) (fun a _ => localBound a)
  have hits : ∑ a, (if ¬Disjoint (cell w i a) A then 2 else 0) ≤ 2*A.card := by
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (hit_bound w i A)
  simp only [sum_add_distrib,cell_sum,sum_boole,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,Nat.cast_id] at s
  rw [edges_card,pairSymbols]
  omega

theorem fresh_pos (S : Finset Pos) (h : S.card < 7) : ∃ j : Pos, j ∉ S := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Sᶜ.card by
    rw [card_compl,Fintype.card_fin];omega)
  exact ⟨j,mem_compl.mp hj⟩

end LeapsInBounds.Proofs.QuinaryMore
