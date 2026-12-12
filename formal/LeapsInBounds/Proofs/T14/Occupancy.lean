module

public import LeapsInBounds.Proofs.CircleInTriangleBasic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace LeapsInBounds.Proofs.T14

@[expose] public def Hit (labels : Fin 14 → Fin 16) (j : Fin 16) : Prop :=
  ∃ i, labels i = j

private def cyclePresent (P : Fin 16 → Prop) : Prop :=
    (P 1 ∧ P 10 ∧ P 4 ∧ P 13 ∧ P 5 ∧ P 11) ∨
    (P 1 ∧ P 10 ∧ P 4 ∧ P 13 ∧ P 14 ∧ P 6 ∧ P 12 ∧ P 2) ∨
    (P 1 ∧ P 10 ∧ P 4 ∧ P 7 ∧ P 15 ∧ P 8 ∧ P 14 ∧ P 11) ∨
    (P 1 ∧ P 10 ∧ P 4 ∧ P 7 ∧ P 15 ∧ P 8 ∧ P 6 ∧ P 12 ∧ P 2) ∨
    (P 2 ∧ P 11 ∧ P 13 ∧ P 7 ∧ P 15 ∧ P 8 ∧ P 6 ∧ P 12) ∨
    (P 2 ∧ P 11 ∧ P 5 ∧ P 14 ∧ P 6 ∧ P 12) ∨
    (P 5 ∧ P 13 ∧ P 7 ∧ P 15 ∧ P 8 ∧ P 14)

/- Check the two omitted labels directly. Repeated omitted labels also pass. -/
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 300000 in
private theorem missing_cases : ∀ a b : Fin 16, cyclePresent (fun j => j ≠ a ∧ j ≠ b) := by
  unfold cyclePresent
  decide +kernel

/-- Fourteen distinct labels among sixteen contain every label of at least one cycle. -/
public theorem occupancy (labels : Fin 14 → Fin 16) (inj : Function.Injective labels) :
    (Hit labels 1 ∧ Hit labels 10 ∧ Hit labels 4 ∧ Hit labels 13 ∧ Hit labels 5 ∧ Hit labels 11) ∨
    (Hit labels 1 ∧ Hit labels 10 ∧ Hit labels 4 ∧ Hit labels 13 ∧ Hit labels 14 ∧ Hit labels 6 ∧ Hit labels 12 ∧ Hit labels 2) ∨
    (Hit labels 1 ∧ Hit labels 10 ∧ Hit labels 4 ∧ Hit labels 7 ∧ Hit labels 15 ∧ Hit labels 8 ∧ Hit labels 14 ∧ Hit labels 11) ∨
    (Hit labels 1 ∧ Hit labels 10 ∧ Hit labels 4 ∧ Hit labels 7 ∧ Hit labels 15 ∧ Hit labels 8 ∧ Hit labels 6 ∧ Hit labels 12 ∧ Hit labels 2) ∨
    (Hit labels 2 ∧ Hit labels 11 ∧ Hit labels 13 ∧ Hit labels 7 ∧ Hit labels 15 ∧ Hit labels 8 ∧ Hit labels 6 ∧ Hit labels 12) ∨
    (Hit labels 2 ∧ Hit labels 11 ∧ Hit labels 5 ∧ Hit labels 14 ∧ Hit labels 6 ∧ Hit labels 12) ∨
    (Hit labels 5 ∧ Hit labels 13 ∧ Hit labels 7 ∧ Hit labels 15 ∧ Hit labels 8 ∧ Hit labels 14) := by
  classical
  let used : Finset (Fin 16) := Finset.univ.image labels
  have count : used.card = 14 := by
    change (Finset.univ.image labels).card = 14
    rw [Finset.card_image_of_injective _ inj]
    simp
  have absent : usedᶜ.card = 2 := by
    rw [Finset.card_compl,count]
    decide
  obtain ⟨a,b,_,pair⟩ := Finset.card_eq_two.mp absent
  have criterion (j : Fin 16) : Hit labels j ↔ j ≠ a ∧ j ≠ b := by
    have hu : Hit labels j ↔ j ∈ used := by simp [Hit,used]
    rw [hu]
    have eq : j ∉ used ↔ j = a ∨ j = b := by
      rw [← Finset.mem_compl, pair, Finset.mem_insert, Finset.mem_singleton]
    exact (not_not.symm.trans (not_congr eq)).trans not_or
  change cyclePresent (Hit labels)
  rw [show Hit labels = fun j => j ≠ a ∧ j ≠ b from funext fun j => propext (criterion j)]
  exact missing_cases a b

end LeapsInBounds.Proofs.T14

