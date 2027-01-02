module

public import LeapsInBounds.Proofs.BookRamsey614.Pack

@[expose] public section

/-!
# Testing the intersection of rows with a set of columns
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

theorem full_bit (j : ℕ) : fullMask.testBit j = true ↔ j < 18 := by
  rw [show fullMask = 2^18-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem single_bit (i j : ℕ) : (1 <<< i : ℕ).testBit j = true ↔ j = i := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]

theorem bit_lt {x j : ℕ} (b : x < 2^18) (t : x.testBit j = true) : j < 18 := by
  by_contra! n
  have z := Nat.testBit_lt_two_pow (b.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) n))
  rw [z] at t
  contradiction

theorem bound_bits {x : ℕ} (h : ∀ j, x.testBit j = true → j < 18) : x < 2^18 := by
  have t : x % 2^18 = x := by
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨And.right,fun t => ⟨h j t,t⟩⟩
  exact t ▸ Nat.mod_lt x (by decide : 0 < 2^18)

theorem xor_bit (x y i : ℕ) : (x ^^^ y).testBit i = true ↔
    (x.testBit i = true ∧ y.testBit i ≠ true) ∨ (x.testBit i ≠ true ∧ y.testBit i = true) := by
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem exc_bit (s i : ℕ) :
    (except s).testBit i = true ↔ i < 18 ∧ i ≠ s := by
  simp only [except,xor_bit,ne_eq,full_bit,Nat.testBit_and,Bool.and_eq_true,single_bit]
  tauto

theorem zero_bits {v : ℕ} (h : ∀ i, v.testBit i = true → False) : v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr ⟨fun t => (h i t).elim,by simp⟩

private theorem field_zero {x j : ℕ} (b : x < 2^18)
    (u : ∀ i k, x.testBit i = true → x.testBit k = true → i = k)
    (r : x.testBit j = true) : (x + fullMask).testBit j ≠ true := by
  have v : x = 2^j := by
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_two_pow,decide_eq_true_eq]
    exact ⟨u _ _ r,by rintro rfl;exact r⟩
  have t := bit_lt b r
  have l : 2^j - 1 < (2:ℕ)^18 := by omega
  have p : x + fullMask = 2^18 * 1 + (2^j - 1) := by
    have : 0 < (2:ℕ)^j := by positivity
    unfold fullMask; omega
  rw [p,Nat.testBit_two_pow_mul_add _ l,ite_eq_left t,Nat.testBit_two_pow_sub_one]
  simp

private def masked (g x y i : ℕ) := if x.testBit i then rowBits g i &&& y else 0

private theorem masked_small (g x y i : ℕ) : masked g x y i < 2^18 := by
  unfold masked
  split
  · exact Nat.and_le_left.trans_lt (small_row g i)
  decide

private theorem masked_bit (g x y i j : ℕ) : (masked g x y i).testBit j = true ↔
    x.testBit i = true ∧ (rowBits g i).testBit j = true ∧ y.testBit j = true := by
  unfold masked
  split <;> simp_all [Nat.testBit_and]

private theorem grid {g x y : ℕ} (bx : x < 2^18) (by' : y < 2^18) :
    g &&& (diagonal x * fullMask) &&& (y * rep 20 18) = blocks 20 18 (masked g x y) := by
  apply Nat.eq_of_testBit_eq
  intro t
  obtain ⟨i,j,hj,rfl⟩ : ∃ i j : ℕ, j < 20 ∧ t = 20*i+j := ⟨t/20,t%20,by omega,by omega⟩
  apply Bool.eq_iff_iff.mpr
  have m : ∀ i, masked g x y i < 2^20 := fun i => (masked_small _ _ _ i).trans (by decide)
  rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,
    rep_bit (by'.trans (by decide : 2^18 < 2^20)) hj,diagonal_eq bx,mult_blocks,
    blocks_bit (f:=fun i => (if x.testBit i then 1 else 0)*fullMask)
      (fun _ => by split <;> decide) hj,blocks_bit m hj,masked_bit,row_bit]
  cases e : x.testBit i <;> simp [full_bit]; tauto

theorem atMostOne_of {g x y : ℕ} (bx : x < 2^18) (by' : y < 2^18)
    (u : ∀ i, x.testBit i = true →
      ∀ j k, (rowBits g i).testBit j = true → y.testBit j = true →
        (rowBits g i).testBit k = true → y.testBit k = true → j = k) :
    atMostOne g x y = true := by
  have m : ∀ i, masked g x y i < 2^20 := fun i => (masked_small _ _ _ i).trans (by decide)
  have n : ∀ i, masked g x y i + fullMask < 2^20 := fun i => by
    have := masked_small g x y i
    unfold fullMask; omega
  have a : blocks 20 18 (masked g x y) + fullMask * rep 20 18 =
      blocks 20 18 (fun i => masked g x y i + fullMask) := by
    rw [rep_eq]; simp only [blocks,mul_add,sum_add_distrib]
  simp only [atMostOne,grid bx by',a,beq_iff_eq]
  apply zero_bits
  intro t
  obtain ⟨i,j,hj,rfl⟩ : ∃ i j : ℕ, j < 20 ∧ t = 20*i+j := ⟨t/20,t%20,by omega,by omega⟩
  rw [Nat.testBit_and,Bool.and_eq_true,blocks_bit n hj,blocks_bit m hj]
  rintro ⟨⟨_,h1⟩,_,h2⟩
  apply field_zero (masked_small g x y i) _ h2 h1
  intro k l hk hl
  obtain ⟨a,b,c⟩ := (masked_bit ..).mp hk
  obtain ⟨_,d,e⟩ := (masked_bit ..).mp hl
  exact u i a k l b c d e
end LeapsInBounds.Proofs.BookRamsey614
