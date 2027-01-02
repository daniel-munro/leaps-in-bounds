module
public meta import Lean
public meta import LeapsInBounds.Proofs.TripleSix.Inputs

public meta section
namespace LeapsInBounds.Proofs.TripleSix.Generate
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0


def grid (k : Nat) := digits grids[k]! 11 9

def intersections (g : Array Nat) :=
  g.flatMap fun u => g.map fun v => count (u &&& v)

def invariants (g : Array Nat) :=
  g.map fun u => g.foldl (fun t v => t + (count (u &&& v) + 7 * count v + 2)^3) 0

def bitsOf (A : Array Nat) (v : Nat) : Nat := Id.run do
  let mut m := 0
  for i in [:A.size] do
    if A[i]! == v then m := m ||| (1 <<< i)
  return m

def entryFor (k id : Nat) : Nat := Id.run do
  let g := grid k
  match id with
  | 0 => return pack (intersections g) 3
  | 5 => return (invariants g).foldl (fun z u => z+u*u) 0
  | 6 => return pack (invariants g) 22
  | 7 =>
    let A := invariants g
    return pack (A.map (bitsOf A)) 11
  | _ =>
    let M := g.flatMap fun u =>
      let row := g.map fun v => count (u &&& v)
      (Array.range 6).map (bitsOf row)
    return pack M 11

macro "gridData% " n:num x:ident : term => do
  let id := n.getNat
  match id with
  | 1 => table x widths 3 128
  | 2 => table x lengths 7 128
  | 4 => table x (marks.map tagAt) 182 64
  | _ =>
    let w := #[363,0,0,0,0,40,242,121,726]
    let sizes := #[16,0,0,0,0,128,16,64,8]
    table x ((Array.range 66).map (entryFor · id)) w[id]! sizes[id]!

macro "baseData% " k:ident x:ident : term => do
  let v ← (Array.range 66).mapM fun i => table x (bases i) 55 128
  splitTable k v 0 66

end LeapsInBounds.Proofs.TripleSix.Generate
