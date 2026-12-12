module

public import LeapsInBounds.Proofs.K11.Field
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Kissing11Field

/-- Flip head coordinates independently and the three tail coordinates together. -/
def signRow (r : Row) (mask : Nat) : Row := fun t =>
  if mask.testBit (if t.val < 8 then t.val else 8) then (- (r t).1, - (r t).2) else r t

def headOK (r : Row) : Bool :=
  decide (∀ t : Fin 11, t.val < 8 → 0 ≤ (r t).1 ∧ (r t).2 = 0)

private theorem eval_signRow (r : Row) (mask : Nat) (t : Fin 11) :
    eval (signRow r mask) t =
      if mask.testBit (if t.val < 8 then t.val else 8) then -eval r t else eval r t := by
  by_cases h : mask.testBit (if t.val < 8 then t.val else 8) = true
  · simp [signRow, eval, h, neg_mul, neg_add_rev, add_comm]
  · simp [signRow, eval, h]

private theorem eval_head_nonneg (r : Row) (good : headOK r = true)
    (t : Fin 11) (ht : t.val < 8) : 0 ≤ eval r t := by
  have prop : ∀ j : Fin 11, j.val < 8 → 0 ≤ (r j).1 ∧ (r j).2 = 0 :=
    of_decide_eq_true good
  obtain ⟨hp,hq⟩ := prop t ht
  simp only [eval,hq,Int.cast_zero,zero_mul,add_zero]
  exact_mod_cast hp

theorem cross_sound (r s : Row) (hr : headOK r = true) (hs : headOK s = true)
    (hpos : fits r s = true) (hneg : fits r (signRow s 256) = true)
    (m n : Nat) : fits (signRow r m) (signRow s n) = true := by
  let k : Nat := if m.testBit 8 = n.testBit 8 then 0 else 256
  have sign_zero : signRow s 0 = s := by
    funext t
    have hz : ∀ j : Fin 11, (0 : Nat).testBit (if j.val < 8 then j.val else 8) = false := by decide
    simp [signRow, hz t]
  have zero_tail : (0 : Nat).testBit 8 = false := by decide
  have one_tail : (256 : Nat).testBit 8 = true := by decide
  have hk : fits r (signRow s k) = true := by
    by_cases same : m.testBit 8 = n.testBit 8
    · simpa [k,same,sign_zero] using hpos
    · simpa [k,same] using hneg
  apply (fits_iff _ _).mpr
  apply le_trans _ ((fits_iff _ _).mp hk)
  apply Finset.sum_le_sum
  intro t _
  simp only [eval_signRow]
  by_cases head : t.val < 8
  · have zeroBit : ∀ i : Fin 11, i.val < 8 → (256 : Nat).testBit i.val = false := by decide
    have hbit : k.testBit t.val = false := by
      by_cases same : m.testBit 8 = n.testBit 8 <;> simp [k,same,zeroBit t head]
    simp only [ite_eq_left head,hbit,Bool.false_eq_true,ite_false]
    have hp := mul_nonneg (eval_head_nonneg r hr t head) (eval_head_nonneg s hs t head)
    cases m.testBit t.val <;> cases n.testBit t.val <;> simp <;> linarith
  · simp only [ite_eq_right head]
    cases hm : m.testBit 8 <;> cases hn : n.testBit 8 <;> simp [k,hm,hn,zero_tail,one_tail]

end Kissing11Field

