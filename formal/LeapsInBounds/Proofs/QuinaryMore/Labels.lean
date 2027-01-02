module
public import LeapsInBounds.Proofs.QuinaryMore.Check
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

open LeapsInBounds.Proofs.QuinarySeven

/-! Removing one later occurrence from a repeated symbol leaves a
surjection from six rows onto five symbols. Reinsert the row to obtain
one of the 140 normalized columns. -/
abbrev Place := Fin 7
def oldAt (i j q r : ℕ) :=
  valAt q (if r = j then i else if r < j then r else r-1)
def extend (i j q : ℕ) :=
  let a := oldAt i j q
  a 0 + 5*a 1 + 25*a 2 + 125*a 3 + 625*a 4 + 3125*a 5 + 15625*a 6

private theorem table : allBelow (fun j => allBelow (fun i => labels.all fun q =>
    words.contains (extend i j q) &&
    allBelow (fun r => digit (extend i j q) r == oldAt i j q r) 7) j) 7 = true := by
  decide +kernel

def Represents (g : Place → Alpha) (q : ℕ) :=
  ∃ e : Equiv.Perm Alpha, ∀ r, (e (g r)).val = digit q r.val

theorem normalized (g : Place → Alpha) (surj : Function.Surjective g) :
    ∃ q ∈ words, Represents g q := by
  obtain ⟨i,j,lt,eq⟩ : ∃ i j : Place, i < j ∧ g i = g j := by
    obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp [Place,Alpha])
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i,j,h,same⟩
    · exact ⟨j,i,h,same.symm⟩
  let f : Slot → Alpha := fun r => g (j.succAbove r)
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨a,rfl⟩ := surj u
    by_cases e : a = j
    · obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq lt.ne
      exact ⟨s,by rw [show f s = g (j.succAbove s) from rfl,hs,e,eq]⟩
    · obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq e
      exact ⟨s,by simp [f,hs]⟩
  obtain ⟨q,hq,e,he⟩ := other_column f onto
  have t := List.all_eq_true.mp
    (allBelow_ok (allBelow_ok table j.val j.isLt) i.val lt) q hq
  rw [Bool.and_eq_true] at t
  refine ⟨_,List.contains_iff_mem.mp t.1,e,?_⟩
  intro r
  rw [beq_iff_eq.mp (allBelow_ok t.2 r.val r.isLt)]
  have away (u : Place) (ne : u ≠ j) :
      (e (g u)).val = valAt q (if u.val < j.val then u.val else u.val-1) := by
    obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq ne
    rw [← hs,show (e (g (j.succAbove s))).val = valAt q s.val from he s]
    by_cases h : s.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ h,ite_eq_left (show s.castSucc.val < j.val from h)]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
      simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h ⊢
      rw [ite_eq_right (show ¬s.val + 1 < j.val by omega),Nat.add_sub_cancel]
  unfold oldAt
  by_cases eqr : r = j
  · rw [eqr,ite_eq_left rfl,← eq,away i lt.ne,ite_eq_left (show i.val < j.val from lt)]
  · rw [ite_eq_right (fun hh => eqr (Fin.ext hh))]
    exact away r eqr

end LeapsInBounds.Proofs.QuinaryMore
