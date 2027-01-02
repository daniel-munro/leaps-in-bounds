module
public import LeapsInBounds.Proofs.QuinarySeven.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinarySeven
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

/-!
Choose labels for each surjective column of the six active rows.
We may arrange that the repeated entries in the first column are
the first two rows, so only 15³ remaining choices need a packing.
-/
abbrev Alpha := Fin 5
abbrev Slot := Fin 6
def slotCode (i j : Slot) := 6 * j.val + i.val

theorem slot_mem (i j : Slot) (lt : i < j) : slotCode i j ∈ labels := by
  revert i j
  decide +kernel

private theorem value_code (i j r : Slot) :
    valAt (slotCode i j) r.val =
      if r = j then i.val else if r < j then r.val else r.val-1 := by
  revert i j r
  decide +kernel

theorem relabel (g : Slot → Alpha) (all : Function.Surjective g)
    (i j : Slot) (lt : i < j) (eq : g i = g j) :
    ∃ e : Equiv.Perm Alpha, ∀ r, (e (g r)).val = valAt (slotCode i j) r.val := by
  let f : Alpha → Alpha := fun s => g (j.succAbove s)
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨a,rfl⟩ := all u
    by_cases e : a = j
    · obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq lt.ne
      exact ⟨s,by rw [show f s = g (j.succAbove s) from rfl,hs,e,eq]⟩
    · obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq e
      exact ⟨s,by simp [f,hs]⟩
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,rfl⟩)
  have away (r : Slot) (ne : r ≠ j) :
      (p.symm (g r)).val = if r < j then r.val else r.val-1 := by
    obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq ne
    rw [← hs]
    have ap : p.symm (g (j.succAbove s)) = s := p.symm_apply_apply s
    rw [ap]
    by_cases l : s.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ l,ite_eq_left l];rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp l)]
      simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at l ⊢
      split <;> omega
  refine ⟨p.symm,?_⟩
  intro r
  rw [value_code]
  by_cases h : r = j
  · rw [ite_eq_left h,h,← eq,away i lt.ne,ite_eq_left lt]
  · rw [ite_eq_right h];exact away r h

theorem other_column (g : Slot → Alpha) (all : Function.Surjective g) :
    ∃ q ∈ labels, ∃ e : Equiv.Perm Alpha, ∀ r, (e (g r)).val = valAt q r.val := by
  obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp [Slot,Alpha])
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨_,slot_mem _ _ h,relabel g all i j h he⟩
  · exact ⟨_,slot_mem _ _ h,relabel g all j i h he.symm⟩

theorem permute_rows (g : Slot → Alpha) :
    ∃ p : Equiv.Perm Slot, g (p 0) = g (p 1) := by
  obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp [Slot,Alpha])
  let f : Fin 2 → Slot := ![0,1]
  let u : Fin 2 → Slot := ![i,j]
  have inj : Function.Injective u := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [u] <;> grind
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f u (by unfold f;decide) inj
  have hi : p 0 = i := hp 0
  have hj : p 1 = j := hp 1
  exact ⟨p,by rw [hi,hj,he]⟩

end LeapsInBounds.Proofs.QuinarySeven
