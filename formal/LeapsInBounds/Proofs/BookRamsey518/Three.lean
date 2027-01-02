module

public import LeapsInBounds.Proofs.BookRamsey518.Branch

@[expose] public section

/-!
# Ruling out a vertex of local degree three
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


variable (h : Avoiding 4 17 A) {o : V} (hk : deg A o = 18)
    (hm : ∀ i, deg A i ≤ deg A o) (cl : clear A o)
include h hk hm cl

theorem not_three {x : V} (ox : A o x = 1) : b A o x ≠ 1 := by
  intro dx
  let Y := redCommon A o x
  let S := side A o x
  let u := ∑ y ∈ Y, bad (b A o y)
  have cy : (Y.card:ℤ) = 3 := by unfold Y; rw [b_card h ox,dx]; norm_num
  have a (y : V) (hy : y ∈ Y) : b A o y ≤ 3 := by
    have card := b_card h (mem_redCommon.mp hy).1
    have mem : x ∈ redCommon A o y := mem_redCommon.mpr ⟨ox,rev h (mem_redCommon.mp hy).2⟩
    have := card_pos.mpr (show (redCommon A o y).Nonempty from ⟨x,mem⟩)
    omega
  have s0 : 0 ≤ S := sum_nonneg fun y hy => (range_b h (mem_redCommon.mp hy).1).1
  have u1 : u ≤ S := by
    refine sum_le_sum fun y hy => ?_
    have nn := (range_b h (mem_redCommon.mp hy).1).1
    unfold bad; split_ifs <;> omega
  have u2 : S ≤ 3*u := by
    unfold u; rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    have hb := a y hy
    unfold bad; split_ifs <;> omega
  have u3 : u ≤ 3 := by
    have p (y : V) : bad (b A o y) ≤ 1 := by unfold bad; split_ifs <;> omega
    have t := sum_le_sum (s:=Y) fun y _ => p y
    rw [sum_const,nsmul_eq_mul,cy] at t
    exact t.trans (by norm_num)
  let F := if S ≤ 3 then 30-5*S else (0:ℤ)
  have lb (y : V) (hy : y ∈ Y) :
      F + (17-F)*bad (b A o y) ≤ branch A o x y := by
    unfold bad
    split_ifs with p
    · linarith only [costly_neighbor h hk hm cl ox dx hy p]
    · have zero : b A o y = 0 := by have := (range_b h (mem_redCommon.mp hy).1).1; omega
      rw [mul_zero,add_zero]
      unfold F
      split_ifs with sm
      · exact full_neighbor h hk hm cl ox dx hy zero sm
      · exact (prices h hm (mem_redCommon.mp hy).1).1.trans (branch_floor h hm hy)
  have l := sum_le_sum (s:=Y) fun y hy => lb y hy
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,cy,← mul_sum] at l
  change 3*F+(17-F)*u ≤ ∑ y ∈ Y, branch A o x y at l
  have c : 2*S ≤ 3*loss A o x := three_loss h hk cl ox dx
  have v : cost A o x = 5 + 12*loss A o x := by unfold cost fee; rw [dx]; ring
  have t := total_branch h hk hm cl ox
  change cost A o x + (∑ y ∈ Y, branch A o x y) ≤ 72 at t
  by_cases f : S ≤ 3
  · unfold F at l
    rw [ite_eq_left f] at l
    interval_cases S <;> norm_num at l <;> omega
  · unfold F at l
    rw [ite_eq_right f] at l
    omega

end LeapsInBounds.Proofs.BookRamsey518
