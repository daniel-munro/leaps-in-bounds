import LeapsInBounds.Proofs.ZCutEmbed
import LeapsInBounds.Proofs.ZarankiewiczUpperDGH
import LeapsInBounds.Proofs.ZCutPrice

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}


theorem min17 (cl : ClearRect M 5 5 A B) (a : A.card=17) (b : B.card=17)
    (big : 213 ≤ mass M A B) (hi : i ∈ A) : 9 ≤ (marked M B i).card := by
  have t : Cap 5 16 17 204 :=
    cap_flip (grow (r:=16) (square_cap ZarankiewiczUpperDGH.upper_16_5_192) (by decide) (by decide))
  have u := t M (A.erase i) B (by rw [card_erase_of_mem hi,a]) b
    (is_free (sub_mass cl (erase_subset _ _) (Subset.refl _)))
  rw [erase_mass _ _ _ hi] at u
  omega

theorem left_sum (f : I → I → ℤ) (M : Large) (A B : F) :
    ∑ i ∈ A, ∑ j ∈ marked M B i, f i j = ∑ j ∈ B, ∑ i ∈ marked (flipBoard M) A j, f i j := by
  have t (M : Large) (B : F) (i : I) : marked M B i = B.filter fun j => M i j = true := by
    ext
    simp
  simp only [t,sum_filter,flipBoard]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => (sum_filter (fun i => M i j = true) (fun i => f i j)).symm)

def tax (M : Large) (A B : F) (i j : I) : ℤ :=
  fee (marked M B i).card ((marked (flipBoard M) A j).card-1)

theorem erase_at (M : Large) (A : F) (i j : I) :
    marked M (A.erase j) i = (marked M A i).erase j := by
  ext x
  simp [and_assoc]

theorem budget17 (cl : ClearRect M 5 5 A B) (a : A.card=17) (b : B.card=17)
    (big : 213 ≤ mass M A B) :
    ∑ i ∈ A, ∑ j ∈ marked M B i, tax M A B i j ≤ 17*136821 := by
  have h (i) (hi : i ∈ A) : ∑ j ∈ marked M B i, tax M A B i j ≤ 136821 := by
    have c := pick (m:=4) cl hi
    have m := min17 cl a b big hi
    have f := price_bound c (by rw [card_erase_of_mem hi,a]) _ rfl m
      ((card_le_card (mk_sub _ _ _)).trans_eq b)
    refine le_trans (le_of_eq (sum_congr rfl ?_)) f
    intro j hj
    unfold tax
    have t : i ∈ marked (flipBoard M) A j := in_mk.mpr ⟨hi,(in_mk.mp hj).2⟩
    rw [erase_at,card_erase_of_mem t]
  have v := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,a] at v
  exact v

theorem board17 (M : Large) (A B : F) (a : A.card=17) (b : B.card=17)
    (cl : ClearRect M 5 5 A B) : mass M A B ≤ 212 := by
  by_contra! e
  have big : 213 ≤ mass M A B := by omega
  have t : 213 ≤ mass (flipBoard M) B A := by rw [mass_flip];exact big
  have l := budget17 cl a b big
  have r := budget17 (turn cl) b a t
  have y (i) (hi : i ∈ A) :
      21840*((marked M B i).card:ℤ) ≤
        (∑ j ∈ marked M B i, tax M A B i j) +
        (∑ j ∈ marked M B i, tax (flipBoard M) B A j i) := by
    have w (j) (hj : j ∈ marked M B i) :
        21840 ≤ tax M A B i j + tax (flipBoard M) B A j i :=
      corner_price _ _ (min17 cl a b big hi) ((card_le_card (mk_sub _ _ _)).trans_eq b)
        (min17 (turn cl) b a t (mk_sub _ _ _ hj)) ((card_le_card (mk_sub _ _ _)).trans_eq a)
    have w' := sum_le_sum w
    rw [sum_const,nsmul_eq_mul,mul_comm,sum_add_distrib] at w'
    exact w'
  have u := sum_le_sum y
  rw [← mul_sum,← as_sum,sum_add_distrib,
    left_sum (fun i j => tax (flipBoard M) B A j i)] at u
  omega

theorem upper_17_5 : UpperBound 17 5 212 := lift_bound (by decide) board17

#print axioms upper_17_5

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
