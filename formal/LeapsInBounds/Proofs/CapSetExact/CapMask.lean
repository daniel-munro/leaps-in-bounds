/-!
# Cap sets as bit masks: the shared encoding

A point of `F_3^n` is a natural number `i < 3^n`. Its coordinate `k` is the
base-3 digit of weight `3^k`. A set of points is a natural number `m` read as a
bit mask: bit `i` is set exactly when point `i` is in the set.

Everything here is core Lean and computable, so it needs no Mathlib.
-/

namespace LeapsInBounds.Proofs.CapSetExact.CapMask

/-- Coordinate `k` of point `i`. -/
def coord (i k : Nat) : Nat := i / 3 ^ k % 3

/-- The point whose coordinate `k`, for `k < n`, is `f k` reduced mod 3. -/
def ofCoords (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun acc k => acc + f k % 3 * 3 ^ k) 0

/-- The third point of the line through `x` and `y` in `F_3^n`: the `z` with
`x + y + z = 0`. When `x ≠ y` it differs from both. -/
def third (n x y : Nat) : Nat :=
  ofCoords n fun k => 6 - coord x k - coord y k

/-- Point `i` is in the set `m`. -/
def mem (m i : Nat) : Bool := m.testBit i

/-- The number of points of `F_3^n` in the set `m`. -/
def card (n m : Nat) : Nat := ((List.range (3 ^ n)).filter (mem m)).length

/-- `m` is a cap set in `F_3^n`: whenever two distinct points are in `m`, the
third point of their line is not. -/
def isCap (n m : Nat) : Bool :=
  (List.range (3 ^ n)).all fun x => (List.range x).all fun y =>
    !(mem m x && mem m y && mem m (third n x y))

end LeapsInBounds.Proofs.CapSetExact.CapMask
