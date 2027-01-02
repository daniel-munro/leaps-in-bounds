import LeapsInBounds.Proofs.ZCutFlat

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}


/-- Extending the 9 by 11 estimate by one row costs at most six more marks. -/
theorem strip (k : ℕ) (hk : 11≤k) (cl : ClearRect M 4 4 A B) (a : A.card=k)
    (b : B.card=9) : mass M A B ≤ 6*(k:ℤ)+6 := by
  induction k,hk using Nat.le_induction generalizing A with
  | base => exact base72 cl a b
  | succ k h ih =>
    apply grow_face M A B (n:=k) (u:=6*(k:ℤ)+6) a
    · intro x hx
      exact ih (sub_mass cl (erase_subset _ _) (Subset.refl _)) (by
        rw [card_erase_of_mem hx,a]; omega)
    · push_cast
      linarith
theorem trivial (M : Large) (A B : F) : mass M A B ≤ (A.card:ℤ)*B.card := by
  have := full_sum M A B
  omega

theorem cost2 (b : ℕ) : (b:ℤ)*(4-b) ≤ 6-b := by
  have t := small_cost (b+1)
  push_cast at t
  linarith

theorem sharper_cost (sub : ∀ x ∈ D, p x ⊆ P) :
    (∑ j ∈ P, credit p D j) ≤ 6*(D.card:ℤ) - ↑(∑ i ∈ D, (p i).card) := by
  rw [sum_credit sub]
  have e := sum_le_sum (s:=D) (fun i _ => cost2 (p i).card)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ (6:ℤ),← Nat.cast_sum] at e
  exact e

def f10 (n : ℕ) : ℤ := if 11 ≤ n then 8*(n:ℤ)-6 else 5*(n:ℤ)

theorem ten_cost (cl : ClearRect M 4 5 A B) (a : A.card=16) (b : B.card=10) :
    ∑ j ∈ B, f10 (marked (flipBoard M) A j).card ≤ 896 := by
  have src (j) (hj : j ∈ B) : f10 (marked (flipBoard M) A j).card ≤
      credit (vacant M B) A j + 9*(marked (flipBoard M) A j).card
        - (64 - ↑(∑ i ∈ A, (vacant M B i).card)) := by
    have k := pivot_clear (n:=4) cl hj
    have t : (B.erase j).card=9 := by rw [card_erase_of_mem hj,b]
    unfold f10
    split
    · next big =>
      have u := strip _ big k rfl t
      rw [face_mass M _ _ hj,a,b] at u
      norm_num only [Nat.cast_ofNat] at u
      omega
    · have u := trivial M (marked (flipBoard M) A j) (B.erase j)
      rw [t,face_mass M _ _ hj,a,b] at u
      norm_num only [Nat.cast_ofNat] at u
      omega
  have s := sum_le_sum src
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← as_sum,mass_flip,sum_const,nsmul_eq_mul,b] at s
  have c := sharper_cost (p:=vacant M B) (D:=A) (P:=B) (fun _ _ => vac_sub _ _ _)
  have q := full_sum M A B
  rw [a,b] at q
  rw [a] at c
  omega

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
