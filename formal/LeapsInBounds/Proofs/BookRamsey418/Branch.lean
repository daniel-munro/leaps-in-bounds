module

public import LeapsInBounds.Proofs.BookRamsey418.Local

@[expose] public section

/-!
# Finding a complete tree of depth two on both sides of an edge
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open BookRamseyRow4 (cX cycB common_eq_cX costC)

local notation "V" => Fin 43
variable {A : V → V → ℤ}


open scoped Classical

def solid (A : V → V → ℤ) (o x : V) : Prop :=
  common A o x = 3 ∧ ∀ y ∈ redCommon A o x, common A o y = 3
noncomputable def flag (A : V → V → ℤ) (o x : V) : ℤ := if solid A o x then 0 else 1
noncomputable def value (A : V → V → ℤ) (o x : V) : ℤ :=
  if common A o x = 3 then (if solid A o x then 3 else 0) else -2

theorem swap_row (h : Avoiding 3 17 A) (o : V) (f : V → ℤ) :
    (∑ x ∈ redNeighbors A o, ∑ y ∈ redCommon A o x, f y) =
    ∑ y ∈ redNeighbors A o, common A o y * f y := by
  have flip (x : V) : redCommon A o x = (redNeighbors A o).filter (fun y => A y x = 1) := by
    ext y
    simp [h.symm y x]
  have fwd (y : V) : redCommon A o y = (redNeighbors A o).filter (fun x => A y x = 1) := by
    ext x
    simp
  simp_rw [flip, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  rw [← sum_filter, ← fwd y, sum_const, nsmul_eq_mul, card_redCommon h]


variable {o : V} (h : Avoiding 3 17 A) (hk : deg A o = 16) (cl : clear A o)
include h

theorem local_deg {x : V} (ox : A o x = 1) : 0 ≤ common A o x ∧ common A o x ≤ 3 :=
  ⟨by rw [← card_redCommon h]; omega,h.red_cap _ _ ox⟩

include hk cl

theorem pair_loss {x y z : V} (ox : A o x = 1)
    (hy : y ∈ redCommon A o x) (hz : z ∈ redCommon A o x) (ne : y ≠ z) :
    9 ≤ gap A x + common A o x + common A o y + common A o z := by
  obtain ⟨uy,xy⟩ := mem_redCommon.mp hy
  obtain ⟨uz,xz⟩ := mem_redCommon.mp hz
  obtain ⟨_,_,r,s,t,u,v,w,b,e⟩ := BookRamseyRow4.two_page_slack (n:=18) h
    ox uy uz xy xz (cl x ox y hy z hz) ne
  unfold gap
  simp only [common_eq_cX h]
  omega

theorem flag_cost {x : V} (ox : A o x = 1) :
    10 * flag A o x ≤ costC 18 (43:ℕ) 16 7 (common A o x) (16-deg A x) := by
  obtain ⟨lo,hi⟩ := local_deg h ox
  have d := bounded h x
  have full : common A o x = 3 → deg A x = 16 → solid A o x := by
    intro q d0
    refine ⟨q,fun y hy => ?_⟩
    obtain ⟨oy,xy⟩ := mem_redCommon.mp hy
    obtain ⟨z,w,oz,xz,_,_,_,yz,_⟩ :=
      BookRamseyRow4.nbrs3 h ((common_eq_cX h o x).symm.trans q) oy xy
    have p := pair_loss h hk cl ox hy (mem_redCommon.mpr ⟨oz,xz⟩) yz
    have u := local_deg h oy
    have v := local_deg h oz
    unfold gap at p; omega
  have two : common A o x = 2 → deg A x ≤ 15 := by
    intro q
    obtain ⟨y,z,oy,xy,oz,xz,yz⟩ :=
      BookRamseyRow4.pages2 h ((common_eq_cX h o x).symm.trans q)
    have p := pair_loss h hk cl ox (mem_redCommon.mpr ⟨oy,xy⟩)
      (mem_redCommon.mpr ⟨oz,xz⟩) yz
    have u := local_deg h oy
    have v := local_deg h oz
    unfold gap at p; omega
  unfold flag costC
  split
  · interval_cases common A o x <;> norm_num <;> omega
  · rename_i bad
    have p : common A o x = 3 → deg A x ≤ 15 := by
      intro e
      have ne : deg A x ≠ 16 := fun r => bad (full e r)
      omega
    interval_cases common A o x <;> norm_num <;> omega

theorem few_flags : ∑ x ∈ redNeighbors A o, flag A o x ≤ 11 := by
  have b := BookRamseyRow4.cost_row 18 h o 7 (by omega)
  rw [hk] at b
  change _ ≤ 112 at b
  have z : 10 * ∑ x ∈ redNeighbors A o, flag A o x ≤ 112 := by
    rw [redNeighbors,sum_filter,mul_sum]
    refine le_trans (sum_le_sum ?_) b
    intro x _
    rcases h.binary o x with e|e
    · simp [e]
    · simpa [e] using flag_cost h hk cl e
  omega

omit hk cl in
theorem link_row (none : ∀ x ∈ redNeighbors A o, solid A o x →
    ∀ y ∈ redCommon A o x, ¬ solid A o y) (x : V) (hx : x ∈ redNeighbors A o) :
    9 + ∑ y ∈ redCommon A o x, value A o y ≤
      common A o x * value A o x + 13*flag A o x := by
  have hr := mem_redNeighbors.mp hx
  have d := card_redCommon h o x
  by_cases s : solid A o x
  · have r : (∑ y ∈ redCommon A o x, value A o y) = 0 := by
      apply sum_eq_zero
      intro y hy
      simp [value,s.2 y hy,none x hx s y hy]
    rw [r]; simp [flag,value,s,s.1]
  by_cases q : common A o x = 3
  · have b : ∃ y ∈ redCommon A o x, common A o y ≠ 3 := by
      by_contra! z; exact s ⟨q,z⟩
    obtain ⟨y,hy,t⟩ := b
    have r : (∑ z ∈ redCommon A o x, value A o z) ≤ 4 := by
      have u (z : V) : value A o z ≤ 3 := by unfold value; split_ifs <;> norm_num
      have v := sum_le_sum (s:=(redCommon A o x).erase y) fun z _ => u z
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hy] at v
      rw [← add_sum_erase _ _ hy,show value A o y = -2 by simp [value,t]]
      omega
    rw [show value A o x = 0 by simp [value,q,s],show flag A o x = 1 by simp [flag,s]]
    omega
  · have small : ∑ y ∈ redCommon A o x, value A o y ≤ 0 := by
      apply sum_nonpos
      intro y hy
      have ns : ¬solid A o y := by
        intro e
        have yx := (mem_redCommon.mp hy).2
        exact q (e.2 x (mem_redCommon.mpr ⟨hr,by rw [h.symm];exact yx⟩))
      unfold value
      split_ifs <;> omega
    have := local_deg h hr
    rw [show value A o x = -2 by simp [value,q],show flag A o x = 1 by simp [flag,s]]
    omega

theorem solid_edge : ∃ x ∈ redNeighbors A o, solid A o x ∧
    ∃ y ∈ redCommon A o x, solid A o y := by
  by_contra! b
  have t := sum_le_sum (s:=redNeighbors A o) fun x hx => link_row h b x hx
  rw [sum_add_distrib,sum_add_distrib,swap_row h,sum_const,nsmul_eq_mul,
    card_redNeighbors h,hk,← mul_sum] at t
  have u := few_flags h hk cl
  omega

omit h cl in
theorem four_bound (D : ℤ) : cycB 18 43 (deg A o) 4 D 1 < 0 := by
  rw [hk]; unfold cycB; linarith

omit h cl in
theorem five_bound (D : ℤ) : cycB 18 43 (deg A o) 5 D 2 < 0 := by
  rw [hk]; unfold cycB; linarith

end LeapsInBounds.Proofs.BookRamsey418
