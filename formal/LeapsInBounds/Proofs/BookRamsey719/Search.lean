module

public import LeapsInBounds.Proofs.BookRamsey719.Gram

@[expose] public section

/-!
# A row-by-row search for the graph on the good neighbours
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

/- The bit in position 18*i+j stores the (i,j) entry of a partial adjacency
matrix. The first m vertices have degree four, the others degree three. -/
def rowBits (g i : ℕ) := (g >>> (18*i)) % 131072
def joinBits (g i j : ℕ) := g ||| (1 <<< (18*i+j)) ||| (1 <<< (18*j+i))
def prescribed (m i : ℕ) := if i < m then 4 else 3

def rep (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => rep w k + (1 <<< (w*k))

def diagonal (v : ℕ) := (v * rep 17 17) &&& rep 18 17

def pc (a m : ℕ) := diagonal (a % (1 <<< m)) % 63

def capacity (n m i v : ℕ) : Bool :=
  let d := prescribed m i
  let a := pc v 17
  let b := pc v m
  decide (a ≤ d) && decide (3*d+b < n) &&
    (decide (a-b < 2) || decide (n ≤ 12+d)) &&
    (decide (a-b < 3) || decide (n ≤ 11+d))

def clear (g x y : ℕ) :=
  (x &&& y == 0) && (g &&& (x * rep 18 17) &&& (diagonal y * 131071) == 0)

def allowed (n m i j g : ℕ) :=
  let x := rowBits g i
  let y := rowBits g j
  (j == i+1 || j == m || rowBits g (j-1) != y) &&
    capacity n m i (x ||| (1 <<< j)) &&
    capacity n m j (y ||| (1 <<< i)) &&
    clear g x y

/-- Scan the remaining positions of a row. The last argument is the partial graph. -/
def fill (n m i : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, left, g => if left = 0 then [g] else []
  | l+1, j, left, g =>
    if left = 0 then [g] else if left > l+1 then [] else
    (if allowed n m i j g then fill n m i l (j+1) (left-1) (joinBits g i j) else []) ++
      fill n m i l (j+1) left g

def finishRows (n m : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, g => [g]
  | l+1, i, g =>
    (fill n m i l (i+1) (prescribed m i - pc (rowBits g i) 17) g).flatMap
      (finishRows n m l (i+1))

def candidates (n m : ℕ) := finishRows n m n 0 0
end LeapsInBounds.Proofs.BookRamsey719
