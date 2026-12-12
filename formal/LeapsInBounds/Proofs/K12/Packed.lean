module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 20000
/-! A carry-free middle product for the 841-point configuration of Takhanov, Assylbekov, and Yun.
The base is 2^64. Each coordinate is shifted by 10^8. -/
namespace PackedKissing
abbrev V := Fin 12 → Nat
def B : Nat := 18446744073709551616
def H : Nat := 200000000
def forward (b : Nat) (a : V) : Nat := a 0 + b * (a 1 + b * (a 2 + b * (a 3 + b * (a 4 + b * (a 5 + b * (a 6 + b * (a 7 + b * (a 8 + b * (a 9 + b * (a 10 + b * (a 11)))))))))))
def reverse (b : Nat) (a : V) : Nat := a 11 + b * (a 10 + b * (a 9 + b * (a 8 + b * (a 7 + b * (a 6 + b * (a 5 + b * (a 4 + b * (a 3 + b * (a 2 + b * (a 1 + b * (a 0)))))))))))
def ordinaryDot (a v : V) : Nat := (a 0 * v 0 + a 1 * v 1 + a 2 * v 2 + a 3 * v 3 + a 4 * v 4 + a 5 * v 5 + a 6 * v 6 + a 7 * v 7 + a 8 * v 8 + a 9 * v 9 + a 10 * v 10 + a 11 * v 11)
private def low (b : Nat) (a v : V) :=
    (a 0 * v 11) + b * (
    (a 0 * v 10 + a 1 * v 11) + b * (
    (a 0 * v 9 + a 1 * v 10 + a 2 * v 11) + b * (
    (a 0 * v 8 + a 1 * v 9 + a 2 * v 10 + a 3 * v 11) + b * (
    (a 0 * v 7 + a 1 * v 8 + a 2 * v 9 + a 3 * v 10 + a 4 * v 11) + b * (
    (a 0 * v 6 + a 1 * v 7 + a 2 * v 8 + a 3 * v 9 + a 4 * v 10 + a 5 * v 11) + b * (
    (a 0 * v 5 + a 1 * v 6 + a 2 * v 7 + a 3 * v 8 + a 4 * v 9 + a 5 * v 10 + a 6 * v 11) + b * (
    (a 0 * v 4 + a 1 * v 5 + a 2 * v 6 + a 3 * v 7 + a 4 * v 8 + a 5 * v 9 + a 6 * v 10 + a 7 * v 11) + b * (
    (a 0 * v 3 + a 1 * v 4 + a 2 * v 5 + a 3 * v 6 + a 4 * v 7 + a 5 * v 8 + a 6 * v 9 + a 7 * v 10 + a 8 * v 11) + b * (
    (a 0 * v 2 + a 1 * v 3 + a 2 * v 4 + a 3 * v 5 + a 4 * v 6 + a 5 * v 7 + a 6 * v 8 + a 7 * v 9 + a 8 * v 10 + a 9 * v 11) + b * (
    (a 0 * v 1 + a 1 * v 2 + a 2 * v 3 + a 3 * v 4 + a 4 * v 5 + a 5 * v 6 + a 6 * v 7 + a 7 * v 8 + a 8 * v 9 + a 9 * v 10 + a 10 * v 11)))))))))))
private def high (b : Nat) (a v : V) :=
    (a 1 * v 0 + a 2 * v 1 + a 3 * v 2 + a 4 * v 3 + a 5 * v 4 + a 6 * v 5 + a 7 * v 6 + a 8 * v 7 + a 9 * v 8 + a 10 * v 9 + a 11 * v 10) + b * (
    (a 2 * v 0 + a 3 * v 1 + a 4 * v 2 + a 5 * v 3 + a 6 * v 4 + a 7 * v 5 + a 8 * v 6 + a 9 * v 7 + a 10 * v 8 + a 11 * v 9) + b * (
    (a 3 * v 0 + a 4 * v 1 + a 5 * v 2 + a 6 * v 3 + a 7 * v 4 + a 8 * v 5 + a 9 * v 6 + a 10 * v 7 + a 11 * v 8) + b * (
    (a 4 * v 0 + a 5 * v 1 + a 6 * v 2 + a 7 * v 3 + a 8 * v 4 + a 9 * v 5 + a 10 * v 6 + a 11 * v 7) + b * (
    (a 5 * v 0 + a 6 * v 1 + a 7 * v 2 + a 8 * v 3 + a 9 * v 4 + a 10 * v 5 + a 11 * v 6) + b * (
    (a 6 * v 0 + a 7 * v 1 + a 8 * v 2 + a 9 * v 3 + a 10 * v 4 + a 11 * v 5) + b * (
    (a 7 * v 0 + a 8 * v 1 + a 9 * v 2 + a 10 * v 3 + a 11 * v 4) + b * (
    (a 8 * v 0 + a 9 * v 1 + a 10 * v 2 + a 11 * v 3) + b * (
    (a 9 * v 0 + a 10 * v 1 + a 11 * v 2) + b * (
    (a 10 * v 0 + a 11 * v 1) + b * (
    (a 11 * v 0)))))))))))
private theorem convolution (b : Nat) (a v : V) :
    forward b a * reverse b v = low b a v + b^11 * (ordinaryDot a v + b * high b a v) := by
  unfold forward reverse low high ordinaryDot
  ring
def middle (p q : Nat) : Nat := (p * q / B^11) % B
theorem extract (a v : V) (ha : ∀ i, a i ≤ H) (hv : ∀ i, v i ≤ H) :
    middle (forward B a) (reverse B v) = ordinaryDot a v := by
  have hlow : low B a v < B^11 := by
    calc low B a v ≤ low B (fun _ => H) (fun _ => H) := by
           unfold low
           gcongr <;> first | apply ha | apply hv
         _ < B^11 := by decide
  have hmid : ordinaryDot a v < B := by
    calc ordinaryDot a v ≤ ordinaryDot (fun _ => H) (fun _ => H) := by
           unfold ordinaryDot
           gcongr <;> first | apply ha | apply hv
         _ < B := by decide
  unfold middle
  rw [convolution, Nat.add_mul_div_left _ _ (by decide : 0 < B^11), Nat.div_eq_of_lt hlow,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid]

/-- Rows are packed in base 2^64. Their order follows the published
Takhanov–Assylbekov–Yun coordinates used by the witness generator. -/
structure Row where
  forward : Nat
  reverse : Nat
  weight : Nat

def K : Nat := 100000000
def bound : Nat := 99999995^2
def digit (r : Row) (i : Fin 12) : Nat := (r.forward / B^i.val) % B
def coord (r : Row) (i : Fin 12) : ℤ := (digit r i : ℤ) - K
def total (a : V) : Nat :=
  a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 + a 8 + a 9 + a 10 + a 11

abbrev ValidFacts (r : Row) : Prop :=
  (∀ i, digit r i ≤ H) ∧ r.forward = forward B (digit r) ∧
  r.reverse = reverse B (digit r) ∧ r.weight = 2*K*total (digit r) ∧
  bound + r.weight ≤ middle r.forward r.reverse + 120000000000000000

def valid (r : Row) : Bool := decide (ValidFacts r)
def fits (r s : Row) : Bool :=
  decide (2*middle r.forward s.reverse + 240000000000000000 ≤ bound + r.weight + s.weight)

private theorem unpack_pair (r s : Row) (hr : ValidFacts r) (hs : ValidFacts s) :
    middle r.forward s.reverse = ordinaryDot (digit r) (digit s) := by
  calc middle r.forward s.reverse =
      middle (forward B (digit r)) (reverse B (digit s)) := congrArg₂ middle hr.2.1 hs.2.2.1
    _ = _ := extract _ _ hr.1 hs.1

private theorem sum12 (f : Fin 12 → ℤ) :
    (∑ t, f t) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 +
      (f 7 + (f 8 + (f 9 + (f 10 + f 11)))))))))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

private theorem twice_dot (r s : Row) (hr : ValidFacts r) (hs : ValidFacts s) :
    2 * (∑ t, coord r t * coord s t) + (r.weight : ℤ) + (s.weight : ℤ) =
      2 * (middle r.forward s.reverse : ℤ) + 240000000000000000 := by
  rw [hr.2.2.2.1, hs.2.2.2.1, unpack_pair r s hr hs]
  rw [sum12]
  simp only [coord, total, ordinaryDot, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, K]
  ring

theorem valid_norm (r : Row) (h : valid r = true) :
    (bound : ℤ) ≤ ∑ t, coord r t * coord r t := by
  have hr : ValidFacts r := of_decide_eq_true h
  have hN : (bound : ℤ) + r.weight ≤ (middle r.forward r.reverse : ℤ) + 120000000000000000 := by
    exact_mod_cast hr.2.2.2.2
  have hid := twice_dot r r hr hr
  omega

theorem fits_dot (r s : Row) (hr : valid r = true) (hs : valid s = true) (h : fits r s = true) :
    2 * ∑ t, coord r t * coord s t ≤ (bound : ℤ) := by
  have hN : 2*middle r.forward s.reverse + 240000000000000000 ≤ bound + r.weight + s.weight :=
    of_decide_eq_true h
  have hI : 2*(middle r.forward s.reverse : ℤ) + 240000000000000000 ≤
      (bound : ℤ) + r.weight + s.weight := by exact_mod_cast hN
  have hid := twice_dot r s (of_decide_eq_true hr) (of_decide_eq_true hs)
  omega




end PackedKissing
