module

public import LeapsInBounds.Proofs.BookRamsey418.Order
public import LeapsInBounds.Proofs.BookRamsey418.Columns

@[expose] public section

/-!
# Checking many neighbourhoods at once
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


namespace Grid

open Bits

abbrev Matrix := I → I → ℕ

def read (M : Matrix) (s : ℕ) : Pattern := fun i j => (M i j).testBit s

def union {α : Type} (l : List α) (f : α → ℕ) := (l.map f).foldr (· ||| ·) 0

theorem union_iff {α : Type} (l : List α) (f : α → ℕ) (s : ℕ) :
    (union l f).testBit s = true ↔ ∃ i ∈ l, (f i).testBit s = true := by
  unfold union
  induction l with
  | nil => simp
  | cons i is ih => simp [Nat.testBit_or,ih]

def both (a b : ℕ) : ℕ := if a=0 then 0 else a &&& b

@[simp] theorem both_iff (a b s : ℕ) : (both a b).testBit s = true ↔
    a.testBit s = true ∧ b.testBit s = true := by
  unfold both; split <;> simp_all

def either (f : I → ℕ) := union ids f

@[simp] theorem either_iff (f : I → ℕ) (s : ℕ) :
    (either f).testBit s = true ↔ ∃ i, (f i).testBit s = true := by
  simp [either,union_iff,ids_all]

def pair (f g : I → ℕ) := either fun i =>
  both (f i) (either fun j => if i=j then 0 else g j)

theorem pair_iff (f g : I → ℕ) (s : ℕ) : (pair f g).testBit s = true ↔
    ∃ i j, i ≠ j ∧ (f i).testBit s = true ∧ (g j).testBit s = true := by
  simp only [pair,either_iff,both_iff]
  constructor
  · rintro ⟨i,u,j,v⟩
    split at v
    · simp at v
    · exact ⟨i,j,by assumption,u,v⟩
  · rintro ⟨i,j,ne,u,v⟩
    exact ⟨i,u,j,by rwa [ite_eq_right ne]⟩

def path (M : Matrix) (i j a : I) := both (M i a) (M a j)
def via (M : Matrix) (i j : I) := either (path M i j)

def four (M : Matrix) (i : I) :=
  either fun j => if i=j then 0 else pair (path M i j) (path M i j)
def five (M : Matrix) (i : I) :=
  either fun j => both (via M i j) (either fun k => both (M j k) (via M i k))

theorem four_off {M : Matrix} {s : ℕ} (h : Sparse (read M s)) (i : I) :
    (four M i).testBit s = false := by
  apply Bool.eq_false_iff.mpr
  intro p
  obtain ⟨j,v⟩ := (either_iff _ _).mp p
  split at v
  · simp at v
  · simp only [pair_iff,path,both_iff] at v
    obtain ⟨a,b,ne,⟨ia,aj⟩,ib,bj⟩ := v
    exact ne (h.quad i j a b (by assumption) ia aj ib bj)

theorem five_off {M : Matrix} {s : ℕ} (h : Sparse (read M s)) (i : I) :
    (five M i).testBit s = false := by
  apply Bool.eq_false_iff.mpr
  intro p
  simp only [five,either_iff,both_iff,via,path] at p
  obtain ⟨j,⟨a,ia,aj⟩,k,jk,b,ib,bk⟩ := p
  exact h.walk i j k a b ia aj ib bk jk

def longWord (b : ℕ → ℕ) (s n : ℕ) := word (fun i => (b i).testBit s) n

def gt (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (a n ^^^ b n) &&& a n ||| (gt a b n &&& ((a n ^^^ b n) ^^^ (gt a b n)))

theorem gt_iff (a b : ℕ → ℕ) (s n : ℕ) : (gt a b n).testBit s = true ↔
    word (fun i => (b i).testBit s) n < word (fun i => (a i).testBit s) n := by
  induction n with
  | zero => simp [gt,word]
  | succ n ih =>
    have va := word_lt (fun i => (a i).testBit s) n
    have vb := word_lt (fun i => (b i).testBit s) n
    rw [gt,word,word]
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor]
    cases (a n).testBit s <;> cases (b n).testBit s <;> simp [ih] <;> omega

def mainRow (M : Matrix) (i : ℕ) := M (left i) (right i)
def lastRow (M : Matrix) (i : ℕ) := M (tip i) (top i)
def rotate (M : Matrix) (k : ℕ) : Matrix := fun i j => M (perm k i) (perm k j)

def earlier (M : Matrix) := union (List.range 128) fun k =>
  gt (mainRow (rotate M k)) (mainRow M) 16

def reverseLast (M : Matrix) :=
  gt (lastRow (rotate M 128)) (lastRow M) 17

theorem earlier_off {M : Matrix} {s : ℕ} (h : ∀ k : Fin 128,
    cross (turn (read M s) k) ≤ cross (read M s)) : (earlier M).testBit s = false := by
  apply Bool.eq_false_iff.mpr
  intro p
  obtain ⟨k,hk,u⟩ := (union_iff _ _ _).mp p
  exact (not_lt.mpr (h ⟨k,List.mem_range.mp hk⟩)) ((gt_iff _ _ _ _).mp u)

theorem last_off {M : Matrix} {s : ℕ} (h : First (read M s)) :
    (reverseLast M).testBit s = false :=
  Bool.eq_false_iff.mpr fun t => (not_lt.mpr h.2) ((gt_iff _ _ _ _).mp t)

def listed (l : List ℕ) := union l fun i => 1 <<< i

theorem listed_iff (l : List ℕ) (s : ℕ) : (listed l).testBit s = true ↔ s ∈ l := by
  simp [listed,union_iff,Nat.shiftLeft_eq,Nat.testBit_two_pow]

end Grid

end LeapsInBounds.Proofs.BookRamsey418
