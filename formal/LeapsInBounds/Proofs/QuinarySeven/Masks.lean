module
public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinarySeven
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
Four free coordinates are written as one integer in base five. Sets of
inputs are represented by 625-bit natural numbers throughout the finite
search. Each stripe is the set of words having a fixed digit zero.
-/

def digit (x i : ℕ) := x / (5^i) % 5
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
def full : ℕ := ones 625
theorem bit_ones (n j : ℕ) : (ones n).testBit j = decide (j < n) :=
  Nat.testBit_two_pow_sub_one n j

def stripe (i d : ℕ) : ℕ :=
  match i with
  | 0 => 0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421 <<< (1*d)
  | 1 => 0x1f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f00000f800007c00003e00001f <<< (5*d)
  | 2 => 0x1ffffff0000000000000000000000000ffffff80000000000000000000000007fffffc0000000000000000000000003fffffe0000000000000000000000001ffffff <<< (25*d)
  | 3 => 0x1fffffffffffffffffffffffffffffff <<< (125*d)
  | _ => 0

private theorem checked : allBelow (fun i => allBelow (fun d => allBelow (fun x =>
    (stripe i d).testBit x == decide (digit x i = d)) 625) 5) 4 = true := by
  decide +kernel

def line (y i : ℕ) := stripe i (digit y i)
theorem bit_line {x i : ℕ} (hx : x < 625) (hi : i < 4) (y : ℕ) :
    (line y i).testBit x = decide (digit x i = digit y i) := by
  have h := allBelow_ok (allBelow_ok (allBelow_ok checked i hi) (digit y i)
    (Nat.mod_lt _ (by decide))) x hx
  simpa [line, beq_iff_eq, decide_eq_true_eq] using h

def twice (u : ℕ) :=
  let a := line u 0
  let b := line u 1
  let c := line u 2
  let d := line u 3
  (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))

def exc (z v : ℕ) : ℕ := z ^^^ (z &&& v)

@[simp] theorem bit_exc (z v x : ℕ) :
    (exc z v).testBit x = (z.testBit x && !(v.testBit x)) := by
  simp only [exc,Nat.testBit_xor,Nat.testBit_and]
  cases z.testBit x <;> cases v.testBit x <;> rfl

theorem bit_twice {x : ℕ} (hx : x < 625) (u : ℕ) :
    (twice u).testBit x = true ↔ 2 ≤ score x u := by
  simp only [twice,Nat.testBit_or,Nat.testBit_and,bit_line hx (show 0 < 4 by decide),
    bit_line hx (show 1 < 4 by decide),bit_line hx (show 2 < 4 by decide),
    bit_line hx (show 3 < 4 by decide),Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,score]
  split_ifs <;> grind

def Low (z : ℕ) := ∀ i : ℕ, z.testBit i = true → i < 625
theorem full_bit {i : ℕ} : full.testBit i = true ↔ i < 625 := by simp [full,bit_ones]
theorem Low.exc {z} (v : ℕ) (h : Low z) : Low (QuinarySeven.exc z v) :=
  fun i hi => by
    rw [bit_exc, Bool.and_eq_true] at hi
    exact h i hi.1

/- Locate one set bit by hashing the least power of two modulo 653.
The table is only a hint. We test the chosen bit before using it. -/
def guess (z : ℕ) : ℕ :=
  let bit := z ^^^ (z &&& (z-1))
  (0x14651c75521d71da4252630760001dc9890d06528cb8c57676571000001e2682655f9111141e6252daf330478ca395de53768715c84300035000da1e4b29a4002685458085914a544954420f798ca0531296c039335a7120138cc5e8e9975e0f09502876c8e1c8005cd5c11040001510d9940019136e071ea292ccde9a8640025d26e021560a5861621968918ac2987d44d82555c74252e3e22c9906d2845a535fe4a8b66c4000e9f0338ba6a0e112409051d28d1a217e6d8ede9661f65e5b53c467955200a60f770e823c001ce40001045d0005766011651104d8000835489e0dc11654260003e64a053725b821661edc58a8582d1ee37dd09adf41960d00102978d62702480d64159ce82cd4588d285e1921c1d5a61b91cc62b48929d9d1f81f450be60d6b559e37221d429194be493e5438b4c8995ac1b8af2892616c8b53a267fca94adfb2dd9f6c8e5000800edc27c42133cc32ed166a623388c01284d029850553674d6d8d45068d581817e9b9e58f00d7a9ca6653f7de1f5e9886d90c3c98c1a11b95818485310a82f8424b775393a4fb241ba001451d1d69062f00097414ca5d5700026757910985ae11a389487010834364b100053210a454cf627d280e1a60485d658ef09c8d0015b0fd5064d9081a2837463972018261559cab1f1817192d8ac6c165fd2d4007bcb938008745a19b1e87d5b41991f838e70023f40c0097e5035c82274100943d8125a595c415ded73df3831013542358dcd34cd18601c868c52219c078bd5a9e2871189214231dab2b92522a252a1fa678e41fdc1080c2456222fc4c611355b04f55d7d7900c7253e8798742d8b468174c02e929383e9b9511d58b8963256f9990f6b6371bc332c05228cf549da5170ee2315a53d8f89c62802142a9804b06b7f2702e007681e76cd1e39a3e0024f2040f0f25970dec7c900089cc3401b3119b2f1e145d416a924891f938dc03062112d341397c02d3d6198a0582d4ddb8750955b90e8d832144f4690ed5658e186135fc6a9bc067991d8f64e03a587acff72c1a669e0501237e1bf881335ed3c6242c6dc94434313ccec636121a4054724d95cfe065df489be4c93b0ac930c0eb84404930fd779bd4e8923a8033f1bc244026ec0100000 >>> (bit % 653 * 10)) % 1024

def high (z : ℕ) := if z.testBit (guess z) then guess z else z.log2
theorem top_bit {z : ℕ} (hz : z ≠ 0) : z.testBit (high z) = true := by
  unfold high
  split
  · assumption
  · exact Nat.testBit_log2 hz

end LeapsInBounds.Proofs.QuinarySeven
