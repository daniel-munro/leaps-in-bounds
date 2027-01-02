import LeapsInBounds.Proofs.Rim.Eleven
import LeapsInBounds.Proofs.Rim.Classes

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


open LeapsInBounds.Zarankiewicz

theorem ordered {M : Grid} (H : Candidate M) (v : (ones M : ℤ) = 233)
    (h : pop (flipBoard M) ≤ pop M) : False := by
  rcases classified H h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · obtain ⟨u,w⟩ := n11_11 H a b
    exact CaseA.impossible ⟨H,⟨a,u⟩,⟨b,w⟩⟩
  · exact n12_11 H a b
  · obtain ⟨u,w⟩ := n12_12 H a b
    exact CaseB.impossible ⟨H,⟨a,u⟩,⟨b,w⟩,v⟩
  · exact n13_12 H a b
  · exact n13_13 H a b
  · exact n14_13 H a b
  · exact n14_14 H a b

theorem impossible {M : Grid} (H : Candidate M) (v : (ones M : ℤ) = 233) : False := by
  rcases le_total (pop (flipBoard M)) (pop M) with h|h
  · exact ordered H v h
  · exact ordered (reverse H) (by rw [count_flip,v]) h

/-- Every 37 by 37 binary matrix with at least 233 marks contains a rectangle. -/
theorem upper : UpperBound 37 2 232 := by
  intro M h
  by_contra! bad
  let s := univ.filter (fun p : Ix × Ix => M p.1 p.2 = true)
  have big : 233 ≤ s.card := bad
  obtain ⟨t,sub,e⟩ := exists_subset_card_eq big
  let N : Grid := fun i j => decide ((i,j) ∈ t)
  have eq : ones N = 233 := by
    have g : univ.filter (fun p : Ix × Ix => N p.1 p.2 = true) = t := by
      ext p
      simp [N]
    rw [ones,g,e]
  have free : ¬HasAllOnes 2 N := by
    rintro ⟨X,Y,u,v,q⟩
    refine h ⟨X,Y,u,v,?_⟩
    intro i hi j hj
    have p : (i,j) ∈ t := of_decide_eq_true (q i hi j hj)
    exact (mem_filter.mp (sub p)).2
  exact impossible (M := N) ⟨free,by rw [eq]⟩ (by rw [eq];rfl)

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
