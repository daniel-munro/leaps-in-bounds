module
public import LeapsInBounds.Proofs.SymbolPairs
import Mathlib.Tactic

/-!
When all symbol classes have size two, each coordinate is a perfect matching.
With three low rows, four middle rows and one high row, either a coordinate
has a low-low pair, or we can take two disjoint low-middle pairs in distinct
coordinates. For this choice we need at least three unplayed coordinates.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.PairColumns.Matching
open Finset QaryCoveringGame
set_option maxHeartbeats 2000000

abbrev Words := Fin 8 → Fin 10 → Fin 4
abbrev Score := Fin 8 → ℕ
abbrev Indices := Finset (Fin 10)
def Regular (w : Words) := ∀ i a, (cell w i a).card = 2

theorem regular {w : Words} (hmin : ∀ i a, 2 ≤ (cell w i a).card) : Regular w := by
  intro i a
  have hs : ∑ b, (cell w i b).card = 8 := by
    unfold cell
    rw [sum_card_fiberwise_eq_card_filter (univ : Finset (Fin 8)) univ (fun x => w x i)]
    simp
  have ht : ∑ _b : Fin 4, (2 : ℕ) = ∑ b, (cell w i b).card := by rw [hs]; simp
  exact ((sum_eq_sum_iff_of_le fun b _ => hmin i b).mp ht a (mem_univ _)).symm

def Bond (w : Words) (i : Fin 10) (x y : Fin 8) :=
  x ≠ y ∧ cell w i (w x i) = {x,y}

theorem mate {w : Words} (h : Regular w) (i : Fin 10) (x : Fin 8) : ∃ y, Bond w i x y := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (h i (w x i))
  have hx : x ∈ cell w i (w x i) := by simp [cell]
  rw [he, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨_,hab,he⟩
  · exact ⟨_,Ne.symm hab,he.trans (pair_comm _ _)⟩

theorem mate_inj {w : Words} {i : Fin 10} {x u y : Fin 8}
    (h : Bond w i x y) (h' : Bond w i u y) : x = u := by
  have e : w y i = w x i := (mem_filter.mp (show y ∈ cell w i (w x i) by rw [h.2]; simp)).2
  have e' : w y i = w u i := (mem_filter.mp (show y ∈ cell w i (w u i) by rw [h'.2]; simp)).2
  have hx : x ∈ cell w i (w u i) := by simp [cell, ← e, ← e']
  rw [h'.2, mem_insert, mem_singleton] at hx
  exact hx.resolve_right h.1

def AB (w : Words) (m : Score) (e : ℕ) (i : Fin 10) (x y : Fin 8) :=
  Bond w i x y ∧ m x = e ∧ m y = e+1

theorem two_pairs {w : Words} (h : Regular w) {m : Score} {e : ℕ}
    (hrange : ∀ j, m j = e ∨ m j = e+1 ∨ m j = e+2)
    (hA : (univ.filter fun j => m j = e).card = 3)
    (hC : (univ.filter fun j => m j = e+2).card = 1)
    (i : Fin 10) (hno : ∀ x y, Bond w i x y → m x = e → m y ≠ e) :
    ∃ x y u v, AB w m e i x y ∧ AB w m e i u v ∧ x ≠ u ∧ y ≠ v := by
  choose f hf using mate h i
  have inj : Function.Injective f := by
    intro x u he
    have B := hf x
    rw [he] at B
    exact mate_inj B (hf u)
  let A := univ.filter fun j => m j = e
  have H : (A.filter fun j => ¬ m (f j) = e+1).card ≤ 1 := by
    have high : ∀ j ∈ A.filter (fun j => ¬ m (f j) = e+1), f j ∈ univ.filter (fun j => m j = e+2) := by
      intro j hj
      obtain ⟨hj,hn⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_univ _, ((hrange _).resolve_left
        (hno _ _ (hf j) (mem_filter.mp hj).2)).resolve_left hn⟩
    exact card_le_one.mpr fun j hj k hk => inj ((card_le_one.mp hC.le) _ (high j hj) _ (high k hk))
  have U := card_filter_add_card_filter_not (s := A) (fun j => m (f j) = e+1)
  have T : 1 < (A.filter fun j => m (f j) = e+1).card := by
    change A.card = 3 at hA
    omega
  obtain ⟨x,hx,u,hu,hxu⟩ := one_lt_card.mp T
  obtain ⟨hx,hfx⟩ := mem_filter.mp hx
  obtain ⟨hu,hfu⟩ := mem_filter.mp hu
  exact ⟨x, f x, u, f u, ⟨hf _, (mem_filter.mp hx).2, hfx⟩,
    ⟨hf _, (mem_filter.mp hu).2, hfu⟩, hxu, fun he => hxu (inj he)⟩

theorem choosePairs {w : Words} (h : Regular w) {m : Score} {e : ℕ}
    (hrange : ∀ j, m j = e ∨ m j = e+1 ∨ m j = e+2)
    (hA : (univ.filter fun j => m j = e).card = 3)
    (hC : (univ.filter fun j => m j = e+2).card = 1)
    {S : Indices} (hS : 2 < S.card) :
    (∃ i ∈ S, ∃ x y, Bond w i x y ∧ m x = e ∧ m y = e) ∨
      ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∃ x y u v, AB w m e i x y ∧ AB w m e j u v ∧ x ≠ u ∧ y ≠ v := by
  by_cases H : ∃ i ∈ S, ∃ x y, Bond w i x y ∧ m x = e ∧ m y = e
  · exact Or.inl H
  push Not at H
  have two := fun i hi => two_pairs h hrange hA hC i (H i hi)
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hS
  obtain ⟨x,y,_,_,p,-,-,-⟩ := two i hi
  obtain ⟨a,b,ab,hyb⟩ : ∃ a b, AB w m e j a b ∧ y ≠ b := by
    obtain ⟨a,b,c,d,p,q,_,hbd⟩ := two j hj
    by_cases he : y = b
    · exact ⟨c,d,q,he.symm ▸ hbd⟩
    · exact ⟨a,b,p,he⟩
  obtain ⟨c,d,cd,hxc⟩ : ∃ c d, AB w m e k c d ∧ x ≠ c := by
    obtain ⟨a,b,c,d,p,q,hac,_⟩ := two k hk
    by_cases he : x = a
    · exact ⟨c,d,q,he.symm ▸ hac⟩
    · exact ⟨a,b,p,he⟩
  right
  by_cases hxa : x = a
  · by_cases hyd : y = d
    · subst a d
      exact ⟨j,hj,k,hk,hjk,x,b,c,y,ab,cd,hxc,Ne.symm hyb⟩
    · exact ⟨i,hi,k,hk,hik,x,y,c,d,p,cd,hxc,hyd⟩
  · exact ⟨i,hi,j,hj,hij,x,y,a,b,p,ab,hxa,hyb⟩

end LeapsInBounds.Proofs.PairColumns.Matching
