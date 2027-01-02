module

public import LeapsInBounds.Proofs.BookRamsey614.Loss

@[expose] public section

/-!
# A retained deficit bound inside each maximum neighbourhood
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o : V}

def spare (A : Graph) (o : V) := ∑ x ∈ N A o, D A o x * (D A o x - 1)
def localSum (A : Graph) (o : V) := ∑ x ∈ N A o, share A o x

variable (h : Frame A)
include h

theorem Frame.retained (ho : loss A o = 0) :
    6 * load A o + 5 * bill A o + spare A o + localSum A o ≤ 36 := by
  have k : deg A o = 18 := by unfold loss at ho; omega
  have t := CutTheory.retained 14 h.ok o 9
  have lhs : (∑ x, ∑ y, A o x * A o y * D A x y) = localSum A o := by
    simp only [localSum,share,h.weights,mul_sum,mul_assoc]
  change deg A o * (∑ x, ∑ y, A o x * A o y * D A x y) ≤
    ∑ x, A o x * CutTheory.W 14 41 (deg A o) 9 (common A o x) (deg A x) at t
  rw [k,lhs,← h.weights o (fun x => CutTheory.W 14 41 18 9 (common A o x) (deg A x))] at t
  have p (x : V) (hx : x ∈ N A o) :
      CutTheory.W 14 41 18 9 (common A o x) (deg A x) ≤
        36 - 18 * (6 * loss A x + 5 * D A o x + D A o x * (D A o x - 1)) := by
    rw [red_common h.ok o x (mem_N.mp hx)]
    have u := mul_nonneg (deficit_nonnegative h.ok o x) (h.small x)
    unfold loss at u
    unfold CutTheory.W D loss
    nlinarith
  have sub := t.trans (sum_le_sum p)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,h.size,ho] at sub
  unfold load bill spare
  linarith

theorem Frame.budget (ho : loss A o = 0) :
    6 * load A o + 5 * bill A o + localSum A o ≤ 36 := by
  have e : 0 ≤ spare A o := by
    refine sum_nonneg fun x _ => ?_
    nlinarith [BookRamseyRow4.quad_ge (D A o x) 0]
  linarith [h.retained ho]

theorem Frame.paid (ho : loss A o = 0) :
    6 * load A o + 5 * bill A o ≤ 36 := by
  have e : 0 ≤ localSum A o := sum_nonneg fun x _ => (h.rowShare o x).1
  linarith [h.budget ho]

theorem Frame.high (ho : loss A o = 0) :
    load A o ≤ 6 ∧ delta A o = 4 - total A + 2 * load A o ∧
      (load A o ≥ 5 → bill A o = 0) := by
  have t := h.paid ho
  have u := h.toll o
  have v := h.charge o
  have e := h.even_bill o
  rw [ho] at e v
  norm_num at v
  omega

theorem Frame.limits : 0 ≤ total A ∧ total A ≤ 16 ∧ 0 ≤ extra A := by
  obtain ⟨x,hx⟩ := h.full
  have u := h.high hx
  have v := h.toll x
  exact ⟨sum_nonneg (fun i _ => h.small i),by omega,sum_nonneg (fun _ _ => le_max_left _ _)⟩

theorem Frame.maxLoss (i : V) : loss A i ≤ 4 := by
  have e := h.charge i
  have v := h.toll i
  have s := h.rooms i
  have t := h.limits
  by_contra! z
  nlinarith [v.1,v.2,s.2,t.2.1]

theorem Frame.lowLoad (i : V) (pos : 0 < loss A i) :
    total A - 2 ≤ 2 * load A i := by
  have u := h.toll i
  have e := h.charge i
  have v := h.even_bill i
  by_cases z : loss A i = 1
  · have f := h.even_total
    rw [z] at e v
    norm_num at e
    omega
  have z' : 2 ≤ loss A i := by omega
  nlinarith [u.1,u.2]
end LeapsInBounds.Proofs.BookRamsey614
