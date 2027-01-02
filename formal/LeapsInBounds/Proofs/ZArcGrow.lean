import LeapsInBounds.Proofs.ZRecStart

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz Missing Thirteen
namespace Record
namespace Apex
open LeapsInBounds.Proofs.EdgeNeighborhood.Record
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

open Cut

def LongCap : Prop := ∀ (M : Large) (A B : F),
    ClearRect M 4 5 A B → A.card=17 → B.card=12 → mass M A B ≤ 145

def proto : Rules := ⟨12,17,58,3⟩

theorem long_of_tree (t : Reject proto []) : LongCap := by
  intro M A B cl a b
  have h := bound_of_tree t cl a b (by decide) (by decide) (by decide) (by
    intro y hy
    change y ≤ 4 at hy
    change 58 < y + 14 * (8-y)
    omega)
  change (58:ℤ)+mass M A B < 17*12 at h
  omega

/-- Delete one column at a time to extend the bound to all widths at least twelve. -/
theorem long_grow (cap : LongCap) (cl : ClearRect M 4 5 A B) (a : A.card=17)
    (b : 12 ≤ B.card) : mass M A B ≤ 12 * B.card + 1 := by
  generalize eq : B.card = n at *
  induction n, b using Nat.le_induction generalizing B with
  | base => exact cap M A B cl a eq
  | succ n hn ih =>
    rw [←mass_flip]
    apply grow_face _ _ _ eq
      (u:=12*(n:ℤ)+1)
    · intro i hi
      rw [mass_flip]
      exact ih (sub_mass cl (Subset.refl _) (erase_subset _ _)) (by rw [card_erase_of_mem hi,eq];omega)
    · push_cast
      have : (12:ℤ) ≤ n := by exact_mod_cast hn
      linarith

/-- Sum of the degrees past the center of a star. -/
theorem fan_sum (M : Large) (A B : F) (hi : i ∈ A) :
    mass M (A.erase i) (marked M B i) =
      ∑ j ∈ marked M B i, (((marked (flipBoard M) A j).card:ℤ)-1) := by
  rw [← mass_flip,as_sum]
  refine sum_congr rfl fun j hj => ?_
  have m : i ∈ marked (flipBoard M) A j := in_mk.mpr ⟨hi,(in_mk.mp hj).2⟩
  have h := card_pos.mpr (show (marked (flipBoard M) A j).Nonempty from ⟨i,m⟩)
  rw [erase_at,card_erase_of_mem m]
  omega

theorem fan_max (cap : LongCap) (cl : ClearRect M 5 5 A B)
    (a : A.card=18) (hi : i ∈ A) (m : 12 ≤ (marked M B i).card) :
    (∑ j ∈ marked M B i, (((marked (flipBoard M) A j).card:ℤ)-1)) ≤
      12 * (marked M B i).card + 1 := by
  rw [← fan_sum M A B hi]
  exact long_grow cap (pick (m:=4) cl hi) (by rw [card_erase_of_mem hi,a]) m

theorem fan_min (cap : LongCap) (cl : ClearRect M 5 5 A B) (a : A.card=18)
    (b : B.card=17) : mass M A B ≤ 223 := by
  by_contra! bad
  have h (i : I) (hi : i ∈ A) : 12 ≤ (marked M B i).card := by
    have h := board17 _ _ _ (by rw [card_erase_of_mem hi,a]) b
      (sub_mass cl (erase_subset i A) (Subset.refl _))
    rw [erase_mass _ _ _ hi] at h
    omega
  have e := sum_le_sum (fun i hi => fan_max cap cl a hi (h i hi))
  rw [sum_add_distrib,←mul_sum,←as_sum,sum_const,nsmul_eq_mul,a,
    left_sum (fun _ j => ((marked (flipBoard M) A j).card:ℤ)-1)] at e
  have l (j : I) (_ : j ∈ B) : 26*((marked (flipBoard M) A j).card:ℤ)-182 ≤
      ∑ _i ∈ marked (flipBoard M) A j, (((marked (flipBoard M) A j).card:ℤ)-1) := by
    rw [sum_const,nsmul_eq_mul]
    generalize ((marked (flipBoard M) A j).card:ℤ) = x
    rcases le_or_gt x 13 with s|s
    · nlinarith [mul_nonneg (show 0 ≤ 13-x by omega) (show 0 ≤ 14-x by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ x-13 by omega) (show 0 ≤ x-14 by omega)]
  have f := sum_le_sum l
  rw [sum_sub_distrib,←mul_sum,←as_sum,mass_flip,sum_const,nsmul_eq_mul,b] at f
  omega

theorem min_all (cap : LongCap) (cl : ClearRect M 5 5 univ univ)
    (big : 235 ≤ mass M univ univ) (i : I) : 12 ≤ (marked M univ i).card := by
  have e := fan_min cap (turn (sub_mass cl (erase_subset i univ) (Subset.refl _)))
    (by decide) (by rw [card_erase_of_mem (mem_univ _)];decide)
  rw [mass_flip,erase_mass _ _ _ (mem_univ i)] at e
  omega

end Apex
end Record

end LeapsInBounds.Proofs.EdgeNeighborhood
