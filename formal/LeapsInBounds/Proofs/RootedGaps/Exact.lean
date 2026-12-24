module
public import LeapsInBounds.Proofs.RootedGaps.Counting
public import Mathlib.RingTheory.PowerSeries.Basic

/-! Whole-space equivalence, exact identification of the maximal gaps, and
the ordinary generating series. This file is independent of the bounds. -/
@[expose] public section
noncomputable section
namespace Gaps
open Finset
variable {m k r : ℕ} {odd ban : Bool}

def allLengths : (Σ k : ℕ, Pieces m odd ban k r) ≃ Rooted m odd ban r :=
  (Equiv.sigmaCongrRight fun _ => rootedGapEquiv).trans {
    toFun := fun ⟨_,c⟩ => ⟨c.val,c.property.1⟩
    invFun := fun c => ⟨c.val.keep.card,c.val,c.property,rfl⟩
    left_inv := by
      rintro ⟨k,⟨c,h,hk⟩⟩
      subst k; rfl
    right_inv := fun _ => rfl }

def Raw.MaxBlock (c : Raw r) (X : Fin r → Prop) :=
  c.Block X ∧ (∃ x, X x) ∧ ∀ Y, c.Block Y → (∀ x, X x → Y x) → ∀ x, Y x → X x

namespace Frame
variable {g : Fin k → ℕ} (s : Frame r g) {c : Raw r}
lemma block_subset (hk : c.keep = univ.image s.old) {X} (h : c.Block X)
    {i x} (hx : X x) (hi : s.Slot i x) : ∀ y, X y → s.Slot i y := by
  have live (j) : ¬ X (s.old j) := by
    have he : s.old j ∈ c.keep := by rw [hk]; exact mem_image_of_mem _ (mem_univ _)
    exact fun h' => (c.mem_keep _).mp he ⟨X,h,h'⟩
  intro y hy
  constructor
  · by_contra! bad
    exact live i (h.convex hy hx bad (le_of_lt hi.1))
  · by_contra! bad
    rcases lt_or_eq_of_le (show i.val+1 ≤ k from i.isLt) with ht|ht
    · exact live ⟨i.val+1,ht⟩ (h.convex hx hy (le_of_lt hi.2) bad)
    · rw [ht,s.stop] at bad
      exact (not_le_of_gt y.isLt) bad

theorem maximal (hk : c.keep = univ.image s.old) (X : Fin r → Prop) :
    c.MaxBlock X ↔ ∃ i, 0 < g i ∧ X = s.Slot i := by
  constructor
  · rintro ⟨h,⟨x,hx⟩,hm⟩
    rcases s.cover x with ⟨i,rfl⟩ | ⟨i,u,rfl⟩
    · have he : s.old i ∈ c.keep := by rw [hk]; exact mem_image_of_mem _ (mem_univ _)
      exact ((c.mem_keep _).mp he ⟨X,h,hx⟩).elim
    · have hs := s.block_subset hk h hx (s.slot i u)
      exact ⟨i,Nat.zero_lt_of_lt u.isLt,funext fun y => propext
        ⟨hs y,hm _ (s.slot_block c hk i) hs y⟩⟩
  · rintro ⟨i,hi,rfl⟩
    have hx := s.slot i ⟨0,hi⟩
    exact ⟨s.slot_block c hk i,⟨_,hx⟩,fun _ h sub => s.block_subset hk h (sub _ hx) hx⟩
end Frame

theorem deletion_spec (c : Stratum m odd ban k r) :
    let d := deleteGaps c
    let s := Frame.build d.2.1.property
    c.val.keep = univ.image s.old ∧
    (∀ X, c.val.MaxBlock X ↔ ∃ i, 0 < d.2.1.val i ∧ X = s.Slot i) ∧
    (∀ p i, c.val.P p (s.old i) = s.old (d.1.val.P p i)) ∧
    (∀ p i x, c.val.P p (s.fresh i x) = s.fresh i ((d.2.2 i).val p x)) := by
  let d := deleteGaps c
  let s := Frame.build d.2.1.property
  let b := fun i => (d.2.2 i).val
  have e : s.expand d.1.val b = c.val := congrArg Subtype.val (insert_delete c)
  have hk : c.val.keep = univ.image s.old := by rw [← e,s.survivors _ _ d.1.property.2]
  refine ⟨hk,s.maximal hk,?_,?_⟩
  · intro p i
    exact (congrArg (fun a : Raw r => a.P p (s.old i)) e.symm).trans (s.oldP _ b p i)
  · intro p i x
    exact (congrArg (fun a : Raw r => a.P p (s.fresh i x)) e.symm).trans (s.newP _ b p i x)

open PowerSeries
def D : PowerSeries ℕ := PowerSeries.mk fun i => catalan i ^ 2

theorem coefficient (k j : ℕ) : coeff j (D^k) = Dpow k j := by
  induction k generalizing j with
  | zero => rw [pow_zero,coeff_one,Dpow]
  | succ k ih =>
    rw [pow_succ',coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => coeff x D * coeff y (D^k)) j,Dpow,
      Fin.sum_univ_eq_sum_range (fun i => catalan i ^ 2 * Dpow k (j-i))]
    apply sum_congr rfl
    intro i _
    rw [ih]
    simp only [D,coeff_mk]

theorem exact_count (m : ℕ) (odd ban : Bool) (k j : ℕ) :
    Nat.card (Stratum m odd ban k (k+2*j)) =
      Nat.card (Core m odd ban k) * coeff j (D^k) := by
  rw [coefficient,stratum_card]

end Gaps
