module
public import LeapsInBounds.Proofs.FourTen.Masks
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 35000000

/-!
All three-colorings of a list of up to seven rows fit in a 2187-bit mask.
The j-th base-three digit gives the color of row j. When six rows occupy
the selected classes we only need colorings with color classes of size
at most three. The displayed constants are verified below.
-/
def trit (x i : ℕ) := x / 3^i % 3
def paint (i c : ℕ) : ℕ :=
  match i with
  | 0 => 0x1249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249 <<< (1*c)
  | 1 => 0x1c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07 <<< (3*c)
  | 2 => 0x1ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff <<< (9*c)
  | 3 => 0x1ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff <<< (27*c)
  | 4 => 0x1ffffffffffffffffffff00000000000000000000000000000000000000003fffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff00000000000000000000000000000000000000003fffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff <<< (81*c)
  | 5 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff <<< (243*c)
  | 6 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff <<< (729*c)
  | _ => 0

def six : ℕ := 0xd86c36ef7f86dfefe0dbbdfeefa2fbdffefff06dfefe7ffbffcfeff6c036ef7fbbe8bef7ffbffcefa2fbe8a00a2fbe8bee7ffbffdefa2fbbfdeed806dfefe7ffbffcfeff6c1ffefff7be8beeff7bb60feff6c3fdeed86c36000
def colorings (n : ℕ) : ℕ :=
  if n == 5 then ones 243 else if n == 6 then six else 0

def digits (n x : ℕ) := (List.range n).map (trit x)
def smallClasses (l : List ℕ) := l.count 0 ≤ 3 ∧ l.count 1 ≤ 3 ∧ l.count 2 ≤ 3

private theorem checkPaint : allBelow (fun i => allBelow (fun c => allBelow
    (fun j => (paint i c).testBit j == decide (trit j i = c)) 2187) 3) 7 = true := by
  decide +kernel

theorem paint_spec {x i c : ℕ} (hx : x < 2187) (hi : i < 7) (hc : c < 3) :
    (paint i c).testBit x = true ↔ trit x i = c := by
  have e := allBelow_ok (allBelow_ok (allBelow_ok checkPaint _ hi) _ hc) _ hx
  rw [beq_iff_eq] at e
  rw [e,decide_eq_true_eq]

private theorem checkSix : allBelow (fun j =>
    six.testBit j == (decide ((digits 6 j).count 0 ≤ 3) &&
      decide ((digits 6 j).count 1 ≤ 3) && decide ((digits 6 j).count 2 ≤ 3))) 729 = true := by
  decide +kernel

theorem six_spec {x : ℕ} (hx : x < 729) :
    six.testBit x = true ↔ smallClasses (digits 6 x) := by
  have e := allBelow_ok checkSix _ hx
  rw [beq_iff_eq] at e
  simp only [e,smallClasses,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

def joinColor : List ℕ → ℕ
  | [] => 0
  | h::t => h + 3 * joinColor t

theorem joinColor_lt (l : List ℕ) (h : ∀ a ∈ l, a < 3) :
    joinColor l < 3^l.length := by
  induction l with
  | nil => decide
  | cons a t ih =>
    have tlt := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (by simp)
    rw [joinColor,List.length_cons,pow_succ]
    omega

theorem trit_join (l : List ℕ) (h : ∀ a ∈ l, a < 3) (i : ℕ) (hi : i < l.length) :
    trit (joinColor l) i = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have ha := h a (by simp)
    cases i with
    | zero =>
      simp [joinColor,trit,Nat.mod_eq_of_lt ha]
    | succ i =>
      have hi' : i < t.length := by simpa using hi
      have aux := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) i hi'
      simp only [List.getElem_cons_succ,trit,joinColor,pow_succ',← Nat.div_div_eq_div_mul]
      rw [show (a + 3 * joinColor t) / 3 = joinColor t by omega]
      exact aux

theorem digits_join (l : List ℕ) (h : ∀ a ∈ l, a < 3) :
    digits l.length (joinColor l) = l := by
  apply List.ext_getElem
  · simp [digits]
  intro i hi hj
  simp only [digits,List.getElem_map,List.getElem_range]
  exact trit_join l h i hj

theorem colorings_spec (l : List ℕ) (h : ∀ a ∈ l, a < 3) (len : l.length = 5 ∨ l.length = 6)
    (sm : l.length = 6 → smallClasses l) :
    (colorings l.length).testBit (joinColor l) = true := by
  have b := joinColor_lt l h
  rcases len with hl|hl
  · rw [hl] at b ⊢
    simpa [colorings, bit_ones] using b
  · have a := digits_join l h
    rw [hl] at a b ⊢
    change six.testBit (joinColor l) = true
    rw [six_spec b,a]
    exact sm hl

end LeapsInBounds.Proofs.FourTen
