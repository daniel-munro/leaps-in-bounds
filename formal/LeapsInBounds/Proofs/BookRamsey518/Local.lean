module

public import LeapsInBounds.Proofs.BookRamsey518.Degree
public import LeapsInBounds.Proofs.BookRamsey518.Cycles

@[expose] public section

/-!
# Degree losses and local deficiencies at a maximum vertex
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


open LeapsInBounds.Proofs.BookRamsey520 (W rooted_row two_page_bound k4_sum)

def loss (A : V → V → ℤ) (o x : V) := deg A o - deg A x
def b (A : V → V → ℤ) (o x : V) := 4 - common A o x
def fee (d a : ℤ) := d*(4+d)+(10+2*d)*a
def cost (A : V → V → ℤ) (o x : V) := fee (b A o x) (loss A o x)
def clearAt (A : V → V → ℤ) (o x : V) :=
  ∀ y ∈ redCommon A o x, ∀ z ∈ redCommon A o x, A y z = 0
def clear (A : V → V → ℤ) (o : V) := ∀ x, A o x = 1 → clearAt A o x
def side (A : V → V → ℤ) (o x : V) := ∑ y ∈ redCommon A o x, b A o y

variable (h : Avoiding 4 17 A)
include h

theorem budget {o : V} (hk : deg A o = 18 ∨ deg A o = 19) :
    (∑ x ∈ redNeighbors A o, cost A o x) ≤ if deg A o = 18 then 72 else 212 := by
  let w := fun x => W 18 46 (deg A o) (deg A o - 10) (common A o x) (deg A x)
  have eq (x : V) : w x =
      (if deg A o = 18 then 72 else 212) - deg A o * cost A o x := by
    unfold w W cost fee loss b
    rcases hk with e|e <;> rw [e] <;> norm_num <;> ring
  have a : 0 ≤ ∑ x ∈ redNeighbors A o, w x := by
    have t := rooted_row 18 h o (deg A o - 10)
    unfold redNeighbors
    rw [sum_filter]
    apply t.trans
    refine sum_le_sum fun x _ => ?_
    change A o x * w x ≤ _
    rcases h.binary o x with e|e <;> simp [e]
  simp_rw [eq] at a
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_redNeighbors h,← mul_sum] at a
  rcases hk with e|e <;> rw [e] at a ⊢ <;> norm_num at a ⊢ <;> omega

theorem range_b {o x : V} (ox : A o x = 1) : 0 ≤ b A o x ∧ b A o x ≤ 4 := by
  unfold b
  have := h.red_cap _ _ ox
  have nn := card_redCommon h o x
  omega

theorem prices {o : V} (hm : ∀ v, deg A v ≤ deg A o) {x : V} (ox : A o x = 1) :
    0 ≤ cost A o x ∧ 10*loss A o x ≤ cost A o x ∧ 5*b A o x ≤ cost A o x := by
  have nn : 0 ≤ loss A o x := sub_nonneg.mpr (hm x)
  obtain ⟨q0,q4⟩ := range_b h ox
  unfold cost fee
  interval_cases b A o x <;> constructor <;> first | linarith | constructor <;> linarith

theorem nb_cap {o x y z : V} (ox : A o x = 1) (cy : clearAt A o x)
    (hy : y ∈ redCommon A o x) (hz : z ∈ redCommon A o x) (ne : y ≠ z) :
    2*deg A o - 37 + b A o x + b A o y + b A o z ≤ loss A o x := by
  have t := two_page_bound 18 h ox (mem_redCommon.mp hy).1 (mem_redCommon.mp hz).1
    (mem_redCommon.mp hy).2 (mem_redCommon.mp hz).2 (cy y hy z hz) ne
  unfold loss b
  linarith

theorem nb_one {o x y : V} (ox : A o x = 1) (cy : clearAt A o x)
    (small : b A o x ≤ 2) (hy : y ∈ redCommon A o x) :
    2*deg A o - 37 + b A o x + b A o y ≤ loss A o x := by
  have pn : 0 < ((redCommon A o x).erase y).card := by
    rw [card_erase_of_mem hy]; have := card_redCommon h o x; unfold b at small; omega
  obtain ⟨z,hz⟩ := card_pos.mp pn
  obtain ⟨ne,hz⟩ := mem_erase.mp hz
  linarith only [nb_cap h ox cy hy hz ne.symm,(range_b h (mem_redCommon.mp hz).1).1]

theorem nb_zero {o x : V} (ox : A o x = 1) (cy : clearAt A o x)
    (small : b A o x ≤ 2) : 2*deg A o - 37 + b A o x ≤ loss A o x := by
  have pn : 0 < (redCommon A o x).card := by
    have := card_redCommon h o x; unfold b at small; omega
  obtain ⟨y,hy⟩ := card_pos.mp pn
  linarith only [nb_one h ox cy small hy,(range_b h (mem_redCommon.mp hy).1).1]

end LeapsInBounds.Proofs.BookRamsey518
