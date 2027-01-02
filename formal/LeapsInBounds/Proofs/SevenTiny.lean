import LeapsInBounds.Proofs.SevenBase
import LeapsInBounds.Proofs.SevenRoot

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY GY.R37

theorem two_side : RamseyProp 3 2 3 := by
  intro G
  by_cases e : Gᶜ.CliqueFree 2
  · left
    rw [cliqueFree_two] at e
    rw [←compl_compl G,e,compl_bot]
    exact (not_cliqueFree_iff_top_isContained 3).2 (IsContained.refl _)
  · exact Or.inr e

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}


theorem start_one (h : S.card = 1) : Covered G S pool1 := by
  obtain ⟨u,rfl⟩ := card_eq_one.mp h
  exact ⟨[0],by decide,[u],by simp,by simp,rfl⟩

theorem start_two (h : S.card = 2) (hi : IndepLt G S 2) : Covered G S pool2 := by
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp h
  have adj : G.Adj u v := by
    by_contra eq
    have st : Stable G {u,v} := by
      intro a ha b hb
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact G.irrefl
      · exact eq
      · exact fun t => eq t.symm
      · exact G.irrefl
    have := hi _ (Subset.refl _) st
    omega
  refine ⟨[1,0],by decide,[u,v],by simp [hne],by simp,?_⟩
  simp [deck,row,tag,adj]

end LeapsInBounds.Proofs.Seven
