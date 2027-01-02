module

public import Mathlib.Tactic

@[expose] public section

/-!
# Parallel checking of Boolean assignments in the kernel

An integer stores a column of bits. Bit s records the value on assignment s.
A list of columns represents a nonnegative integer on every assignment.
-/

namespace LeapsInBounds.Proofs.BookRamsey418.Bits

def ones (n : ℕ) := (1 <<< (2^n)) - 1

theorem read_ones (n s : ℕ) : (ones n).testBit s = decide (s < 2^n) := by
  simp only [ones,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]

def var : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i =>
    if i = n then ones n <<< (2^n)
    else let q := var n i; q ||| (q <<< (2^n))

theorem width (n i t : ℕ) (h : 2^n ≤ t) : (var n i).testBit t = false := by
  induction n generalizing t with
  | zero => simp [var]
  | succ n ih =>
    rw [pow_succ] at h
    rw [var]; split
    · rw [Nat.testBit_shiftLeft, read_ones,decide_eq_false (show ¬ t-2^n < 2^n by omega),Bool.and_false]
    · dsimp only
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih t (by omega),
        ih (t-2^n) (by omega),Bool.and_false,Bool.or_false]

theorem assignments (n : ℕ) (f : ℕ → Bool) :
    ∃ s < 2^n, ∀ i < n, (var n i).testBit s = f i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨s,hs,old⟩ := ih
    cases v : f n with
    | false =>
      refine ⟨s, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      by_cases k : i = n
      · subst i; simp [var,Nat.testBit_shiftLeft,show ¬s ≥ 2^n by omega,v]
      · simp only [var,ite_eq_right k,Nat.testBit_or,Nat.testBit_shiftLeft,
          decide_eq_false (show ¬s ≥ 2^n by omega),Bool.false_and,Bool.or_false]
        exact old i (by omega)
    | true =>
      refine ⟨2^n + s, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      by_cases k : i = n
      · subst i
        simp [var,Nat.testBit_shiftLeft,read_ones,hs,v]
      · simp only [var,ite_eq_right k,Nat.testBit_or,Nat.testBit_shiftLeft,
          width n i (2^n+s) (by omega),decide_eq_true (show 2^n+s ≥ 2^n by omega),
          Bool.true_and,Bool.false_or,Nat.add_sub_cancel_left]
        exact old i (by omega)

theorem read_var {n i s : ℕ} (hi : i < n) (hs : s < 2^n) :
    (var n i).testBit s = s.testBit i := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [var]
    by_cases k : i = n
    · subst i
      rw [ite_eq_left rfl,Nat.testBit_shiftLeft,read_ones]
      by_cases e : s < 2^n
      · simp [Nat.testBit_lt_two_pow e, show ¬s ≥ 2^n by omega]
      · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) hs]
        rw [pow_succ] at hs
        simp [show s ≥ 2^n by omega, show s-2^n < 2^n by omega]
    · have lt : i < n := by omega
      rw [ite_eq_right k]
      dsimp only
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases e : s < 2^n
      · simp [ih lt e,show ¬s ≥ 2^n by omega]
      · rw [pow_succ] at hs
        have h : 2^n ≤ s := by omega
        rw [width n i s h,decide_eq_true h,Bool.false_or,Bool.true_and,
          ih lt (show s - 2^n < 2^n by omega)]
        simpa only [Nat.add_sub_of_le h] using
          (Nat.testBit_two_pow_add_gt lt (s - 2^n)).symm

def num (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::bs => (b.testBit s).toNat + 2*num s bs

def adc : List ℕ → List ℕ → ℕ → List ℕ
  | [], [], c => [c]
  | x::xs, [], c => (x ^^^ c) :: adc xs [] (x &&& c)
  | [], y::ys, c => (y ^^^ c) :: adc [] ys (y &&& c)
  | x::xs, y::ys, c => (x ^^^ y ^^^ c) :: adc xs ys ((x &&& y) ||| ((x ^^^ y) &&& c))
termination_by xs ys _ => xs.length + ys.length

theorem num_adc (s : ℕ) (xs ys : List ℕ) (c : ℕ) :
    num s (adc xs ys c) = num s xs + num s ys + (c.testBit s).toNat := by
  induction xs,ys,c using adc.induct with
  | case1 c => simp [adc,num]
  | case2 x xs c ih =>
    rw [adc]; simp only [num,ih,Nat.testBit_xor,Nat.testBit_and]
    cases x.testBit s <;> cases c.testBit s <;> simp <;> omega
  | case3 y ys c ih =>
    rw [adc]; simp only [num,ih,Nat.testBit_xor,Nat.testBit_and]
    cases y.testBit s <;> cases c.testBit s <;> simp <;> omega
  | case4 x xs y ys c ih =>
    rw [adc,num,ih,num,num]
    simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and]
    cases x.testBit s <;> cases y.testBit s <;> cases c.testBit s <;> simp <;> omega

def scale (b : ℕ) (k : ℕ) : List ℕ :=
  if k = 0 then [] else (if k%2 = 1 then b else 0) :: scale b (k/2)
termination_by k
decreasing_by omega

theorem num_scale (s b k : ℕ) : num s (scale b k) = (b.testBit s).toNat*k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [scale]
    split
    · subst k; simp [num]
    · rw [num,ih (k/2) (by omega)]
      split <;> cases v : b.testBit s <;> simp <;> omega

def combine (p q : List ℕ) := adc p q 0

@[simp] theorem num_combine (s : ℕ) (x y : List ℕ) :
    num s (combine x y) = num s x + num s y := by simp [combine,num_adc]

def ge : ℕ → List ℕ → ℕ
  | _, [] => 0
  | 0, a::as => a ||| ge 0 as
  | n+1, _::as => ge n as

theorem read_ge (s n : ℕ) (x : List ℕ) :
    (ge n x).testBit s = decide (2^n ≤ num s x) := by
  induction x generalizing n with
  | nil => simp [ge,num]
  | cons a as ih =>
    cases n with
    | zero =>
      rw [ge,Nat.testBit_or,ih,num]
      cases h : a.testBit s <;> simp
      omega
    | succ n =>
      rw [ge,ih,num,pow_succ]
      cases h : a.testBit s <;> simp <;> omega

def test (n w t : ℕ) (x : List ℕ) := ge w (combine x (scale (ones n) (2^w-t)))

theorem read_test {s n w t : ℕ} (x : List ℕ) (hs : s < 2^n) (ht : t ≤ 2^w) :
    (test n w t x).testBit s = decide (t ≤ num s x) := by
  rw [test,read_ge,num_combine,num_scale,read_ones,decide_eq_true hs]
  simp; omega

end LeapsInBounds.Proofs.BookRamsey418.Bits
