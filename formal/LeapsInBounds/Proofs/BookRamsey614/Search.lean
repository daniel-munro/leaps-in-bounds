module

public import LeapsInBounds.Proofs.BookRamsey614.Order

@[expose] public section

/-!
# Checking the five possible neighbourhood types
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

/- Types 0 and 1 are regular. Type 2 has one degree-three vertex.
Types 3 and 4 have two degree-four vertices. In types 1, 2, and 4
we allow an exceptional position at which codegree three may occur. -/
def centre (c : ℕ) : ℕ :=
  if c = 1 then 0 else if c = 2 then 1 else if c = 4 then 2 else 18

def fullMask : ℕ := 262143
def rowBits (g i : ℕ) := (g >>> (20*i)) % 262144
def joinBits (g i j : ℕ) := g ||| (1 <<< (20*i+j)) ||| (1 <<< (20*j+i))

def rep (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => rep w k + (1 <<< (w*k))

def diagonal (v : ℕ) := (v * rep 19 18) &&& rep 20 18
def pc (a : ℕ) := diagonal (a % 262144) % 31

/-- Test that every row in x intersects y at most once. We use fields
of 20 bits. For an 18-bit field s, adding 2^18−1 has the low bits of
s−1, with no carry into the next field. -/
def atMostOne (g x y : ℕ) : Bool :=
  let z := g &&& (diagonal x * fullMask) &&& (y * rep 20 18)
  (z + fullMask * rep 20 18) &&& z == 0

def except (z : ℕ) := fullMask ^^^ ((1 <<< z) &&& fullMask)

def side (c g j x y : ℕ) : Bool :=
  j == centre c || atMostOne g (x &&& except (centre c)) y

/-- If the new edge i,j closes a square through v, its other corner
belongs to z. In type 3 exclude a disjoint square at the other deficient
vertex. In type 4 the square must contain position 2. -/
def corner (c g i j x y v : ℕ) : Bool :=
  if !(x.testBit v) then true else
  let z := rowBits g v &&& y
  if z == 0 then true else if c == 2 then false else
  let mask := z ||| (1 <<< i) ||| (1 <<< j) ||| (1 <<< v)
  let b := 1-v
  if mask.testBit b then false else if c == 4 then mask.testBit 2 else
  let free := fullMask ^^^ mask
  atMostOne g (free ^^^ (1 <<< b)) (rowBits g b &&& free)

def allowed (c i j g : ℕ) : Bool :=
  let x := rowBits g i
  let y := rowBits g j
  (j == i+1 || decide (j ≤ fixed c) || rowBits g (j-1) != y) &&
    (x &&& y == 0) && decide (pc y < presc c j) &&
    (decide (2 ≤ c) || i != 0 || j != 1) &&
    side c g j x y && side c g i y x &&
    (decide (c ≤ 1) ||
      (corner c g i j x y 0 && corner c g j i y x 0 &&
        (c == 2 || (corner c g i j x y 1 && corner c g j i y x 1))))

def advance (c i g : ℕ) : Bool :=
  let a := pc (rowBits g 0 &&& rowBits g 1)
  i != 1 || if c == 0 then decide (a ≤ 1) else if c == 1 then decide (3 ≤ a) else true

def fill (c i : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, left, g => if left = 0 then [g] else []
  | l+1, j, left, g =>
    if left = 0 then [g] else if left > l+1 then [] else
    (if allowed c i j g then fill c i l (j+1) (left-1) (joinBits g i j) else []) ++
      fill c i l (j+1) left g

def nextRows (c i g : ℕ) :=
  (fill c i (18-(i+1)) (i+1) (presc c i - pc (rowBits g i)) g).filter (advance c i)

def finish (c : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, g => [g]
  | k+1, i, g => (nextRows c i g).flatMap (finish c k (i+1))

def candidates (c : ℕ) := finish c 18 0 0
end LeapsInBounds.Proofs.BookRamsey614
