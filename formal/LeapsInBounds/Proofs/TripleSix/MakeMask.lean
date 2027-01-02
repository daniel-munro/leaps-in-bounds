module
public meta import Lean
public meta import LeapsInBounds.Proofs.TripleSix.Pack

public meta section
namespace LeapsInBounds.Proofs.TripleSix.Generate
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0


def masks (id : Nat) : Array Nat := Id.run do
  let wt := (Array.range 512).map count
  if id == 0 then return wt
  let mut v := #[]
  for x in [:(if id == 1 then 16 else 512)] do
    let mut s := 0
    for y in [:512] do
      let ok := match id with
      | 1 => decide (wt[y]! ≤ x)
      | 2 => x &&& y != 0
      | 3 => let z := x &&& y; z &&& (z-1) != 0
      | 4 => x &&& y == x
      | 5 => x &&& y &&& (511 ^^^ (y <<< 1)) == 0
      | _ => decide (wt[x]! < wt[y]! ∨ (wt[x]! = wt[y]! ∧ x ≤ y))
      if ok then s := s ||| (1 <<< y)
    v := v.push s
  return v

macro "maskTable% " n:num x:ident : term => do
  let id := n.getNat
  table x (masks id) (if id == 0 then 4 else 512) (if id == 0 then 512 else if id == 1 then 16 else 32)

end LeapsInBounds.Proofs.TripleSix.Generate
