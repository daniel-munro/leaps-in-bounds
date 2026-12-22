module
public import LeapsInBounds.Proofs.C1794.Terminal

@[expose] public section
namespace C1794.Terminal
open Finset

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem catalog : ∀ d : I, ∀ a ∈ (univ : Side).powersetCard 4,
    d ∈ a → first d ∈ a → (a,other d a) ∈ choices d := by decide +kernel

theorem union_full {a b : Side} (wa : a.card = 4) (wb : b.card = 4)
    (meet1 : (a ∩ b).card = 1) : a ∪ b = univ := by
  have m := card_union_add_card_inter a b
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ,Fintype.card_fin]
  omega

theorem in_choices {d : I} {a b : Side} (wa : a.card = 4) (wb : b.card = 4)
    (meet1 : a ∩ b = {d}) (f : first d ∈ a) : (a,b) ∈ choices d := by
  have full := union_full wa wb (by rw [meet1,card_singleton])
  have hd : d ∈ a ∧ d ∈ b := mem_inter.mp (by rw [meet1]; simp)
  have eq : b = other d a := by
    ext i
    have m : i ∈ a ∨ i ∈ b := mem_union.mp (by rw [full]; simp)
    have n : i ∈ a ∧ i ∈ b ↔ i = d := by rw [← mem_inter,meet1,mem_singleton]
    simp only [other,mem_insert,mem_sdiff,mem_univ,true_and]
    tauto
  rw [eq]
  exact catalog d a (mem_powersetCard.mpr ⟨subset_univ _,wa⟩) hd.1 f

end C1794.Terminal
