module
public meta import Lean
public meta import LeapsInBounds.Proofs.TripleSix.MakeGrids

public meta section
namespace LeapsInBounds.Proofs.TripleSix.Generate
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0


/-! Expand the base patterns under the permutations preserving the pair
multiplicities. The proof independently checks completeness of this
table by traversing all legal permutations. It also checks that each
row of the table lists at most the allowed number of blocks. -/

def tryNext (m col a : Array Nat) (j : Nat) : Bool := Id.run do
  if col[j]! != col[a.size]! then return false
  for h in [:a.size] do
    if m[11*j + a[h]!]! != m[11*a.size + h]! then return false
  return true

partial def transforms (m col a : Array Nat) (used : Nat) : Array (Array Nat) := Id.run do
  if a.size == 11 then return #[a]
  let mut out := #[]
  for j in [:11] do
    if !used.testBit j && tryNext m col a j then
      out := out ++ transforms m col (a.push j) (used ||| (1 <<< j))
  return out

def changeLabel (p : Array Nat) (t : Nat) := Id.run do
  let mut u := 0
  for i in [:11] do
    if t.testBit p[i]! then u := u ||| (1 <<< i)
  return u

def domain (k : Nat) : Array (Array Nat) := Id.run do
  let g := grid k
  let group := transforms (intersections g) (invariants g) #[] 0
  let mut a := #[]
  let words := (bases k).map fun v => digits v widths[k]! 11
  for p in group do
    for w in words do
      let key := ((w.map (changeLabel p)).qsort (· < ·)).foldl (fun n x => (n <<< 11) + x) 0
      a := a.push key
  let mut u := #[]
  let mut last := 0
  for x in a.qsort (· < ·) do
    if x != last then
      u := u.push (digits x widths[k]! 11).reverse
      last := x
  return u

def shapesOf : Array (Array (Array Nat)) := (Array.range 66).map domain

def setsOfFive := (Array.range 2048).filter (fun t => count t == 5)

def atomTable : Array Nat := Id.run do
  let mut v := Array.replicate 2048 0
  for i in [:setsOfFive.size] do v := v.set! setsOfFive[i]! (i+1)
  return v

def incidenceRow (d : Array (Array Nat)) : Array Nat := Id.run do
  let mut v := Array.replicate 2048 0
  for i in [:d.size] do
    for b in d[i]! do v := v.set! b (v[b]! ||| (1 <<< i))
  return setsOfFive.map fun t => v[t]!

macro "indices% " x:ident : term => table x atomTable 9 512
macro "numChoices% " x:ident : term => table x (shapesOf.map Array.size) 12 128
macro "incidences% " k:ident x:ident : term => do
  let v ← shapesOf.mapM fun d =>
    table x (incidenceRow d) d.size (min 512 (16384/d.size))
  splitTable k v 0 66

end LeapsInBounds.Proofs.TripleSix.Generate
