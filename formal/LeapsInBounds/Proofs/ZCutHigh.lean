import LeapsInBounds.Proofs.ZCutFlat

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}


def f13 (n : ℕ) : ℤ :=
  736*(n:ℤ) - (if n=11 then 90 else 0) - 8*(↑(n-12):ℤ)

def f14 (n : ℕ) : ℤ :=
  14*(n:ℤ) - (if 11≤n then 1 else 0)

theorem thirteen_min (cl : ClearRect M 4 5 A B) (a : A.card=16) (b : B.card=13)
    (h : 150 ≤ mass M A B) (j) (hj : j ∈ B) : 11 ≤ (marked (flipBoard M) A j).card := by
  have e := low_column (k:=139) M A B
    (fun _ t w => base139 (sub_mass cl (Subset.refl _) t) a (by omega)) hj
  omega

theorem big13 (cl : ClearRect M 4 5 A B) (a : A.card=16) (b : B.card=13)
    (high : mass M A B = 150) (hj : j ∈ B) :
    2 - (if (marked (flipBoard M) A j).card=11 then 1 else 0) ≤ credit (vacant M B) A j := by
  have v := thirteen_min cl a b high.ge _ hj
  have d := rect eleven twelve _ 12 v (by decide) M _ (B.erase j) rfl
    (by rw [card_erase_of_mem hj,b]) (pivot_clear (n:=4) cl hj)
  have q := full_sum M A B
  rw [a,b,high] at q
  rw [face_mass M A B hj,a,b] at d
  simp only [allowance,Nat.cast_ofNat,show ¬(12:ℕ)=11 by decide,or_false] at d
  split_ifs at * <;> omega

theorem thirteen_cost (cl : ClearRect M 4 5 A B) (a : A.card=16) (b : B.card=13) :
    ∑ j ∈ B, f13 (marked (flipBoard M) A j).card ≤ 109664 := by
  have t := prior cl a (by omega)
  rw [b] at t
  change mass M A B ≤ 150 at t
  by_cases h : mass M A B=150
  · have p (j) (hj : j ∈ B) :
        f13 (marked (flipBoard M) A j).card ≤
          728*(marked (flipBoard M) A j).card + 98*credit (vacant M B) A j - 100 := by
      have := big13 cl a b h hj
      have := thirteen_min cl a b h.ge _ hj
      unfold f13
      split_ifs at * <;> omega
    have s := sum_le_sum p
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← as_sum,mass_flip,h,
      sum_const,nsmul_eq_mul,b] at s
    have c := cost_sum (p:=vacant M B) (D:=A) (P:=B) (fun _ _ => vac_sub _ _ _)
    have q := full_sum M A B
    rw [a,b,h] at q
    rw [a] at c
    omega
  · have u (j) (_ : j ∈ B) : f13 (marked (flipBoard M) A j).card ≤
        736*(marked (flipBoard M) A j).card := by unfold f13;split <;> omega
    have s := sum_le_sum u
    rw [← mul_sum,← as_sum,mass_flip] at s
    omega

theorem fourteen_cost (cl : ClearRect M 4 5 A B) (a : A.card=16) (b : B.card=14) :
    ∑ j ∈ B, f14 (marked (flipBoard M) A j).card ≤ 2240 := by
  have t := prior cl a (by omega)
  rw [b] at t
  change mass M A B ≤ 161 at t
  by_cases h : mass M A B=161
  · have p (j) (hj : j ∈ B) :
        f14 (marked (flipBoard M) A j).card =
          14*(marked (flipBoard M) A j).card - 1 := by
      have e := low_column (k:=150) M A B (by
        intro P p t
        have q := prior (sub_mass cl (Subset.refl _) p) a (by omega)
        rw [show P.card=13 by omega] at q
        exact q) hj
      unfold f14
      split <;> omega
    rw [sum_congr rfl p,sum_sub_distrib,← mul_sum,← as_sum,mass_flip,h,
      sum_const,nsmul_eq_mul,b]
    decide
  · have u (j) (_ : j ∈ B) : f14 (marked (flipBoard M) A j).card ≤
        14*(marked (flipBoard M) A j).card := by unfold f14;split <;> omega
    have s := sum_le_sum u
    rw [← mul_sum,← as_sum,mass_flip] at s
    omega

theorem last16 (cl : ClearRect M 4 5 A B) (a : A.card=16) (b : B.card=16) :
    mass M A B ≤ 183 := by
  rw [← mass_flip]
  apply grow_face _ _ _ (n:=15) (u:=172) b _ (by decide)
  intro j hj
  rw [mass_flip]
  have t := prior (sub_mass cl (Subset.refl _) (erase_subset j B)) a
    (by rw [card_erase_of_mem hj,b];decide)
  rw [card_erase_of_mem hj,b] at t
  exact t

theorem last17 (cl : ClearRect M 4 5 A B) (a : A.card=16) (b : B.card=17) :
    mass M A B ≤ 194 := by
  rw [← mass_flip]
  apply grow_face _ _ _ (n:=16) (u:=183) b _ (by decide)
  intro j hj
  rw [mass_flip]
  exact last16 (sub_mass cl (Subset.refl _) (erase_subset j B)) a (by rw [card_erase_of_mem hj,b])

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
