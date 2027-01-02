module
public import LeapsInBounds.Proofs.TripleSix.DomainData
public import LeapsInBounds.Proofs.TripleSix.Match


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


/-- A proposed map takes positions in the marked root to positions
in the marked neighbour. Only the equality of pair counts is needed. -/
def classMask (k i : ℕ) := (sameColor k >>> (11*i)) &&& 2047

def contact (k v c : ℕ) := (meetMask k >>> (11*(6*v+c))) &&& 2047

def cut (k i p : ℕ) : ℕ → ℕ
  | 0 => classMask k i
  | j+1 => cut k i p j &&& contact k (at4 p j) (common k j i)

def mapped (p base r : ℕ) : ℕ :=
  recordBits (fun i => base.testBit (11*r + at4 p i)) 11

def candidate (k p base : ℕ) : ℕ → ℕ
  | 0 => allChoices k
  | r+1 => candidate k p base r &&& incidence k (mapped p base r)

def checkMap (k a n p : ℕ) :=
  allTo (fun b => candidate k p (pattern k (a+b)) (width k) != 0) n

def traverse (k a n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, p, _ => checkMap k a n p
  | d+1, p, free =>
    let i := 10-d
    everyBit (fun j => traverse k a n d (p ||| (j <<< (4*i))) (free ^^^ (1 <<< j))) 11
      (cut k i p i &&& free)

def checkType (k a n : ℕ) := traverse k a n 11 0 2047

def verifyMasks (k : ℕ) := allTo (fun i =>
  allTo (fun j => (decide (color k i = color k j) ==
    (classMask k i).testBit j) && (contact k i (common k i j)).testBit j) 11) 11
