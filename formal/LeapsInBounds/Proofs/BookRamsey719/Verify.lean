module

public import LeapsInBounds.Proofs.BookRamsey719.Completeness

@[expose] public section

/-!
# Exact integer tests for the Gram inequality
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | l+1 => sumZ f l + f l

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | l+1 => f l && allBelow f l

def entry (a t i : ℕ) : ℤ := Int.ofNat ((a >>> (5*(17*t+i))) % 32) - 16

def fieldEnergy (n g a t : ℕ) : ℤ :=
  let w := entry a t
  let s := sumZ w n
  12*s*s + sumZ (fun i =>
    let x := w i
    let y := sumZ (fun j => if (rowBits g i).testBit j then w j else 0) n
    10*x*x-7*x*y-y*y) n

def exam (n g k c a : ℕ) : Bool :=
  let lb := -(Int.ofNat c)
  allBelow (fun i => allBelow (fun j =>
    decide (lb ≤ sumZ (fun t => entry a t i * entry a t j) k)) i) n &&
  decide (sumZ (fieldEnergy n g a) k + (Int.ofNat c)*(8*(Int.ofNat n)-76) < 0)

structure Test where
  k : ℕ
  c : ℕ
  a : ℕ

def checkMany (n : ℕ) : List ℕ → List Test → Bool
  | [], [] => true
  | g::gs, t::ts => exam n g t.k t.c t.a && checkMany n gs ts
  | _, _ => false

theorem sumZ_eq (f : ℕ → ℤ) (n : ℕ) : sumZ f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ,ih,sum_range_succ]

theorem allBelow_of {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    intro i hi
    by_cases e : i = n
    · subst i; exact h.1
    exact ih h.2 i (by omega)

theorem field_eq {n g : ℕ} {B : Array2} (e : ∀ i < n, ∀ j < n, array g i j = B i j)
    (a t : ℕ) : fieldEnergy n g a t = energy n B (entry a t) := by
  unfold fieldEnergy energy
  simp only [sumZ_eq,sq, mul_assoc]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have d : productAt n B (entry a t) i =
      ∑ j ∈ range n, if (rowBits g i).testBit j then entry a t j else 0 := by
    refine sum_congr rfl fun j hj => ?_
    rw [← e i (mem_range.mp hi) j (mem_range.mp hj),array]
    split <;> simp
  rw [d]

theorem exam_sound {n g k c a : ℕ} {B : Array2}
    (h : exam n g k c a = true)
    (e : ∀ i < n, ∀ j < n, array g i j = B i j) (p : Admissible n B) : False := by
  unfold exam at h
  obtain ⟨w,z⟩ := Bool.and_eq_true _ _ |>.mp h
  have hc : 0 ≤ Int.ofNat c := Int.natCast_nonneg _
  have l (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < i) :
      -(Int.ofNat c) ≤ dot k (entry a) i j := by
    simpa only [sumZ_eq,dot] using of_decide_eq_true (allBelow_of (allBelow_of w i hi) j hj)
  have a' (i) (hi : i < n) (j) (hj : j < n) :
      -(Int.ofNat c) ≤ dot k (entry a) i j := by
    rcases lt_trichotomy j i with t|t|t
    · exact l i hi j t
    · subst j
      exact le_trans (b:=0) (by omega) (sum_nonneg fun x _ => mul_self_nonneg _)
    simpa only [dot,mul_comm] using l j hj i t
  have bad := of_decide_eq_true z
  rw [sumZ_eq,sum_congr rfl (fun i _ => field_eq e a i)] at bad
  exact (not_lt_of_ge (p k (entry a) (Int.ofNat c) (by omega) a')) bad

def Excluded (n : ℕ) (gs : List ℕ) : Prop :=
  ∀ g ∈ gs, ∀ B : Array2, (∀ i < n, ∀ j < n, array g i j = B i j) → Admissible n B → False

theorem checked {n : ℕ} {gs : List ℕ} (ts : List Test) (h : checkMany n gs ts = true) :
    Excluded n gs := by
  induction gs generalizing ts with
  | nil => simp [Excluded]
  | cons g gs ih =>
    cases ts with
    | nil => simp [checkMany] at h
    | cons t ts =>
      rw [checkMany,Bool.and_eq_true] at h
      intro x hx B e p
      rcases List.mem_cons.mp hx with rfl|q
      · exact exam_sound h.1 e p
      exact ih ts h.2 x q B e p
end LeapsInBounds.Proofs.BookRamsey719
