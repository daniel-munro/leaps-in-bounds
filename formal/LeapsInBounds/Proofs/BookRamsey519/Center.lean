module

public import LeapsInBounds.Proofs.BookRamsey519.Degree

@[expose] public section

/-!
# A vertex with four neighbors of local degree four
-/

namespace LeapsInBounds.Proofs.BookRamsey519

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 48
variable {A : V → V → ℤ}


open LeapsInBounds.Proofs.BookRamsey520 (W rooted_row two_page_bound k4_sum)

def loss (A : V → V → ℤ) (x : V) := 19-deg A x
def fee (q a : ℤ) := (4-q)*(9-q)+(18-2*q)*a
def cost (A : V → V → ℤ) (o x : V) := fee (common A o x) (loss A x)
def clearAt (A : V → V → ℤ) (o x : V) :=
  ∀ y ∈ redCommon A o x, ∀ z ∈ redCommon A o x, A y z = 0
def Center (A : V → V → ℤ) (o x : V) :=
  A o x = 1 ∧ deg A x = 19 ∧ clearAt A o x ∧ common A o x = 4 ∧
  ∀ y ∈ redCommon A o x, common A o y = 4

variable (h : Avoiding 4 18 A)
include h

theorem budget {o : V} (hk : deg A o = 19) : (∑ x ∈ redNeighbors A o, cost A o x) ≤ 126 := by
  have eq (x : V) : W 19 48 19 9 (common A o x) (deg A x) = 126 - 19 * cost A o x := by
    unfold W cost fee loss; ring
  have a : 0 ≤ ∑ x ∈ redNeighbors A o, (126 - 19 * cost A o x) := by
    have t := rooted_row 19 h o 9
    rw [hk] at t
    norm_num at t
    unfold redNeighbors
    rw [sum_filter]
    apply t.trans
    refine sum_le_sum fun x _ => ?_
    rcases h.binary o x with b|b <;> simp [b,eq]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_redNeighbors h,hk,← mul_sum] at a
  omega

theorem prices {o : V} (hm : ∀ v, deg A v ≤ 19) {x : V} (ox : A o x = 1) :
    0 ≤ cost A o x ∧ 10*loss A x ≤ cost A o x ∧ 6*(4-common A o x) ≤ cost A o x := by
  have nn : 0 ≤ loss A x := sub_nonneg.mpr (hm x)
  have q0 : 0 ≤ common A o x := by rw [← card_redCommon h]; omega
  have q4 := h.red_cap _ _ ox
  unfold cost fee
  interval_cases common A o x <;> constructor <;> first | linarith | constructor <;> linarith

theorem light {o : V} (hk : deg A o = 19) (hm : ∀ v, deg A v ≤ 19) :
    ∃ x ∈ redNeighbors A o, 6*cost A o x - 20*loss A x +
      5*(∑ y ∈ redCommon A o x, loss A y) < 40 := by
  by_contra! high
  have all := sum_le_sum (s:=redNeighbors A o) fun i hi => high i hi
  rw [sum_const,nsmul_eq_mul,card_redNeighbors h,hk,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,← mul_sum,← mul_sum,swap_row h] at all
  have b : (∑ i ∈ redNeighbors A o, common A o i * loss A i) ≤ 4*∑ i ∈ redNeighbors A o, loss A i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h.red_cap _ _ (mem_redNeighbors.mp hi))
      (sub_nonneg.mpr (hm i))
  linarith only [budget h hk,all,b]

theorem center_exists {o : V} (hk : deg A o = 19) (hm : ∀ v, deg A v ≤ 19) :
    ∃ x, Center A o x := by
  obtain ⟨x,hx,f⟩ := light h hk hm
  have ox := mem_redNeighbors.mp hx
  have g := prices h hm ox
  have nn (i : V) : 0 ≤ loss A i := sub_nonneg.mpr (hm i)
  have sn := sum_nonneg (s:=redCommon A o x) fun i _ => nn i
  have a : loss A x = 0 := by have := g.2.1; have hnn := nn x; omega
  have d : deg A x = 19 := by unfold loss at a; omega
  have c : 3 ≤ common A o x := by have := g.2.2; omega
  have ht : clearAt A o x := by
    intro y hy z hz
    rcases h.binary y z with b|b
    · exact b
    have e := k4_sum h ox (mem_redCommon.mp hy).1 (mem_redCommon.mp hz).1
      (mem_redCommon.mp hy).2 (mem_redCommon.mp hz).2 b
    rw [hk,d] at e
    norm_num at e
    have s := pair_lower _ (loss A) nn hy hz (red_ne h b)
    have mn : 8 ≤ loss A y + loss A z := by unfold loss; omega
    have := g.1
    omega
  have full (y : V) (hy : y ∈ redCommon A o x) : common A o x = 4 ∧ common A o y = 4 := by
    have pn : 0 < ((redCommon A o x).erase y).card := by
      rw [card_erase_of_mem hy]; have := card_redCommon h o x; omega
    obtain ⟨z,hz⟩ := card_pos.mp pn
    obtain ⟨ne,hz⟩ := mem_erase.mp hz
    obtain ⟨oy,xy⟩ := mem_redCommon.mp hy
    obtain ⟨oz,xz⟩ := mem_redCommon.mp hz
    have b := two_page_bound 19 h ox oy oz xy xz (ht _ hy _ hz) ne.symm
    rw [hk,d] at b
    constructor <;> linarith [h.red_cap _ _ ox,h.red_cap _ _ oy,h.red_cap _ _ oz]
  have r := card_redCommon h o x
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (redCommon A o x).card by omega)
  exact ⟨x,ox,d,ht,(full y hy).1,fun j hj => (full j hj).2⟩

end LeapsInBounds.Proofs.BookRamsey519
