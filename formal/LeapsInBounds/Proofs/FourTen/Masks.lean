module
public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-!
Four free coordinates are written as one integer in base four. Sets of
inputs are represented by 256-bit natural numbers throughout the finite
search. Each stripe is the set of words having a fixed digit zero.
-/

def digit (x i : ℕ) := x / (4^i) % 4
def score (x y : ℕ) :=
  (if digit x 0 = digit y 0 then 1 else 0) +
  (if digit x 1 = digit y 1 then 1 else 0) +
  (if digit x 2 = digit y 2 then 1 else 0) +
  (if digit x 3 = digit y 3 then 1 else 0)

theorem score_comm (x y : ℕ) : score x y = score y x := by simp [score,eq_comm]

theorem score_triangle (x y z : ℕ) : score x y + score y z ≤ 4 + score x z := by
  have one (i : ℕ) :
      (if digit x i = digit y i then 1 else 0) + (if digit y i = digit z i then 1 else 0)
      ≤ 1 + (if digit x i = digit z i then 1 else 0) := by
    split_ifs <;> omega
  have a := one 0
  have b := one 1
  have c := one 2
  have d := one 3
  unfold score
  omega

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && allBelow p n

theorem allBelow_ok {n : ℕ} {p : ℕ → Bool} (h : allBelow p n = true) :
    ∀ x < n, p x = true := by
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    intro x hx
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl|hl
    · exact h.1
    · exact ih h.2 x hl

def ones (n : ℕ) := 2^n - 1
def full : ℕ := ones 256
theorem bit_ones (n j : ℕ) : (ones n).testBit j = decide (j < n) :=
  Nat.testBit_two_pow_sub_one n j

def stripe (i d : ℕ) : ℕ :=
  match i with
  | 0 => 0x1111111111111111111111111111111111111111111111111111111111111111 <<< (1*d)
  | 1 => 0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f <<< (4*d)
  | 2 => 0xffff000000000000ffff000000000000ffff000000000000ffff <<< (16*d)
  | 3 => 0xffffffffffffffff <<< (64*d)
  | _ => 0

private theorem checked : allBelow (fun i => allBelow (fun d => allBelow (fun x =>
    (stripe i d).testBit x == decide (digit x i = d)) 256) 4) 4 = true := by
  decide +kernel

def line (y i : ℕ) := stripe i (digit y i)
theorem bit_line {x i : ℕ} (hx : x < 256) (hi : i < 4) (y : ℕ) :
    (line y i).testBit x = decide (digit x i = digit y i) := by
  have h := allBelow_ok (allBelow_ok (allBelow_ok checked i hi) (digit y i)
    (Nat.mod_lt _ (by decide))) x hx
  simpa [line, beq_iff_eq, decide_eq_true_eq] using h

def once (u : ℕ) :=
  line u 0 ||| line u 1 ||| line u 2 ||| line u 3

def twice (u : ℕ) :=
  let a := line u 0
  let b := line u 1
  let c := line u 2
  let d := line u 3
  (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))

def thrice (u : ℕ) :=
  let a := line u 0
  let b := line u 1
  let c := line u 2
  let d := line u 3
  (a &&& b &&& (c ||| d)) ||| (c &&& d &&& (a ||| b))

def exc (z v : ℕ) : ℕ := z ^^^ (z &&& v)

@[simp] theorem bit_exc (z v x : ℕ) :
    (exc z v).testBit x = (z.testBit x && !(v.testBit x)) := by
  simp only [exc,Nat.testBit_xor,Nat.testBit_and]
  cases z.testBit x <;> cases v.testBit x <;> rfl

theorem bit_once {x : ℕ} (hx : x < 256) (u : ℕ) :
    (once u).testBit x = true ↔ 1 ≤ score x u := by
  simp only [once, Nat.testBit_or, bit_line hx (show 0 < 4 by decide),
    bit_line hx (show 1 < 4 by decide),bit_line hx (show 2 < 4 by decide),
    bit_line hx (show 3 < 4 by decide), Bool.or_eq_true,decide_eq_true_eq,score]
  split_ifs <;> grind

theorem bit_twice {x : ℕ} (hx : x < 256) (u : ℕ) :
    (twice u).testBit x = true ↔ 2 ≤ score x u := by
  simp only [twice,Nat.testBit_or,Nat.testBit_and,bit_line hx (show 0 < 4 by decide),
    bit_line hx (show 1 < 4 by decide),bit_line hx (show 2 < 4 by decide),
    bit_line hx (show 3 < 4 by decide),Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,score]
  split_ifs <;> grind

theorem bit_thrice {x : ℕ} (hx : x < 256) (u : ℕ) :
    (thrice u).testBit x = true ↔ 3 ≤ score x u := by
  simp only [thrice,Nat.testBit_or,Nat.testBit_and,bit_line hx (show 0 < 4 by decide),
    bit_line hx (show 1 < 4 by decide),bit_line hx (show 2 < 4 by decide),
    bit_line hx (show 3 < 4 by decide),Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,score]
  split_ifs <;> grind

def Low (z : ℕ) := ∀ i : ℕ, z.testBit i = true → i < 256
theorem full_bit {i : ℕ} : full.testBit i = true ↔ i < 256 := by simp [full,bit_ones]
theorem Low.exc {z} (v : ℕ) (h : Low z) : Low (FourTen.exc z v) :=
  fun i hi => by
    rw [bit_exc, Bool.and_eq_true] at hi
    exact h i hi.1

/- Locate one set bit by hashing the least power of two modulo 269.
The table is only a hint. We test the chosen bit before using it. -/
def guess (z : ℕ) : ℕ :=
  let bit := z ^^^ (z &&& (z-1))
  (0x8687f3884af49989544b60f5089ab78aef55594c00612af60e09c19b35b87d8bcdf05d56be5a754d42007862182ba6f7ac0f500a3ec2249cc63645b9927e678cd8ce00f1975eb55728bf7b5b7376a44e22436500b379a263a0191b2ceaa71df800ad2e108351ec0bca3fa9c3d5251f9dfdc7fa37e24600ba3a93af7fde68308de5d912cf6c0085f24998535f07b6ee5800290dc0347ccc5cbd74417717a5ab4f3d23c5449166d70096b4277a72a32164b2a19f1ae91cff2d82ebc9a8d41efcf9e10039aedd2fe4116b84485206ed000c33cbbc4016aa3cc490d695267120b19ee8fe81c8d3fbe038dce36a47050032bb153b8f9470b0e780d2dfdb690431148e6fe6d1da03136ed0026d010000 >>> (bit % 269 * 8)) % 256

def high (z : ℕ) := if z.testBit (guess z) then guess z else z.log2
def rest (z : ℕ) := exc z (2^high z)
theorem top_bit {z : ℕ} (hz : z ≠ 0) : z.testBit (high z) = true := by
  unfold high
  split
  · assumption
  · exact Nat.testBit_log2 hz

theorem bit_rest (z i : ℕ) : (rest z).testBit i = true ↔ i ≠ high z ∧ z.testBit i = true := by
  simp [rest,Nat.testBit_two_pow,ne_comm,and_comm]

def forallBits (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, z => z == 0
  | t+1, z => z == 0 || (p (high z) && forallBits p t (rest z))

theorem forallBits_ok {p : ℕ → Bool} {t z : ℕ} (h : forallBits p t z = true)
    {i : ℕ} (hi : z.testBit i = true) : p i = true := by
  induction t generalizing z with
  | zero =>
    simp only [forallBits,beq_iff_eq] at h
    simp [h] at hi
  | succ t ih =>
    have hn : z ≠ 0 := fun e => by simp [e] at hi
    simp only [forallBits,Bool.or_eq_true, Bool.and_eq_true,beq_iff_eq] at h
    have hh := h.resolve_left hn
    by_cases e : i = high z
    · rw [e]
      exact hh.1
    · exact ih hh.2 ((bit_rest z i).mpr ⟨e,hi⟩)

end LeapsInBounds.Proofs.FourTen
