module
public meta import Lean

public meta section
namespace LeapsInBounds.Proofs.TripleSix.Generate
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! These helpers build ordinary lookup expressions and theorems.
All numerical input is checked by the subsequent mathematical proofs.
We encode little-endian six-bit digits as in the registry's Packed31. -/

def unpack (s : String) : Nat := Id.run do
  let mut v := 0
  for c in s.toList.reverse do
    if c.isWhitespace then continue
    v := 64*v + (if c == '|' then 44 else c.toNat-48)
  return v

def fieldAt (x start width : Nat) : Nat := (x >>> start) &&& ((1 <<< width)-1)

def digits (x n w : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut a := x
  let m := (1 <<< w)-1
  for _ in [:n] do
    out := out.push (a &&& m)
    a := a >>> w
  return out

def pack (v : Array Nat) (width : Nat) := v.foldr (fun x a => (a <<< width) + x) 0

def count (x : Nat) := Id.run do
  let mut n := x
  let mut a := 0
  while n != 0 do
    n := n &&& (n-1)
    a := a+1
  return a

def perm (code n : Nat) : Array Nat := Id.run do
  let mut seq := Array.range n
  let mut v := code
  let mut ans := #[]
  for _ in [:n] do
    let j := v % seq.size
    v := v / seq.size
    ans := ans.push seq[j]!
    seq := seq.eraseIdx! j
  return ans

def permWord (p : Array Nat) := Id.run do
  let mut inv := Array.replicate p.size 0
  for i in [:p.size] do inv := inv.set! p[i]! i
  return pack (p ++ inv) 4

partial def splitTable (x : Term) (v : Array Term) (a b : Nat) : MacroM Term := do
  if b ≤ a+1 then return v[a]!
  let m := (a+b)/2
  let left ← splitTable x v a m
  let right ← splitTable x v m b
  `(if $x < $(quote m) then $left else $right)

def table (x : Term) (v : Array Nat) (width size : Nat) : MacroM Term := do
  let mut chunks := #[]
  for i in [:(v.size+size-1)/size] do
    let j := i*size
    chunks := chunks.push (quote (pack (v.extract j (j+size)) width))
  let arg ← `($x / $(quote size))
  let lookup ← splitTable arg chunks 0 chunks.size
  `(($lookup >>> ($(quote width) * ($x % $(quote size)))) &&& $(quote ((1 <<< width)-1)))

/-- Macro calls below supply fixed declaration templates with numeric inputs. -/
def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error e => throwError "Generated declaration failed to parse {e}"
  | .ok stx => elabCommand stx

end LeapsInBounds.Proofs.TripleSix.Generate
