module
public import LeapsInBounds.Proofs.TripleSix.Tables
public import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


/-- Number of set positions below n. -/
def countTo (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => countTo x n + (if x.testBit n then 1 else 0)

def recordBits (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => recordBits p n ||| (if p n then 2^n else 0)

def mark (i : ℕ) : ℕ :=
  if i == 0 then 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa else
  if i == 1 then 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc else
  if i == 2 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 else
  if i == 3 then 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00 else
  if i == 4 then 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000 else
  if i == 5 then 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000 else
  if i == 6 then 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000 else
  if i == 7 then 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000 else
  if i == 8 then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000 else
  0

def someHit (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => someHit x n ||| (if x.testBit n then mark n else 0)

def twoHits (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => twoHits x n ||| (if x.testBit n then mark n &&& someHit x n else 0)

def allHit (x : ℕ) : ℕ → ℕ
  | 0 => allWords
  | n+1 => allHit x n &&& (if x.testBit n then mark n else allWords)

def adjOK (x : ℕ) : ℕ → ℕ
  | 0 => allWords
  | n+1 => adjOK x n &&& (if x.testBit n then
      (allWords ^^^ mark n) ||| (if n == 0 then 0 else mark (n-1)) else allWords)

def afterMask (x : ℕ) :=
  (allWords ^^^ cap (wt x)) |||
  ((if wt x == 0 then allWords else allWords ^^^ cap (wt x - 1)) &&&
    (allWords ^^^ (2^x - 1)))

set_option maxHeartbeats 0 in
theorem checkedMarks : ∀ i : Fin 9, mark i.val =
    recordBits (fun x => x.testBit i.val) 512 := by decide +kernel

set_option maxHeartbeats 0 in
theorem checkedCap : ∀ k : Fin 16,
    cap k.val = recordBits (fun x => decide (wt x ≤ k.val)) 512 := by decide +kernel

set_option maxHeartbeats 0 in
theorem checkedTables : ∀ i : Fin 512,
    wt i.val = countTo i.val 9 ∧
    touch i.val = someHit i.val 9 ∧
    twice i.val = twoHits i.val 9 ∧
    required i.val = allHit i.val 9 ∧
    symOK i.val = adjOK i.val 9 ∧
    later i.val = afterMask i.val := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
