module
public meta import Lean
public meta import LeapsInBounds.Proofs.TripleSix.MakeDomains
public meta import LeapsInBounds.Proofs.TripleSix.Images

public meta section
namespace LeapsInBounds.Proofs.TripleSix.Generate
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Generate proofs by consistency of common blocks. This code is a
source of suggestions, with no authority to exclude a single case.
Only the finite checks in Replay and their proofs in Force and Budget
are needed for soundness. -/

structure LinkData where
  k : Nat
  labels : Array Nat
  full : Nat
  blocks : Array Nat
  support : Array Nat
  deriving Inhabited

def liftBlock (p : Array Nat) (t : Nat) := Id.run do
  let mut b := 1 <<< p[11]!
  for i in [:11] do
    if t.testBit i then b := b ||| (1 <<< p[i]!)
  return b

def findBlocks (k : Nat) := Id.run do
  let mut masks := Array.replicate 2048 0
  let mut keys := #[]
  let dom := shapesOf[k]!
  for i in [:dom.size] do
    for t in dom[i]! do
      if masks[t]! == 0 then keys := keys.push t
      masks := masks.set! t (masks[t]! ||| (1 <<< i))
  return (keys,masks)

def possible : Array (Array Nat × Array Nat) := (Array.range 66).map findBlocks

def linkData (r : Nat) : LinkData := Id.run do
  let k := marks[r]!%128
  if k == 127 then return default
  let p := pointsAt r
  let (keys,vals) := possible[k]!
  let mut a := #[]
  let mut v := Array.replicate 4096 0
  for t in keys do
    let b := liftBlock p t
    a := a.push b
    v := v.set! b vals[t]!
  return ⟨k,p,(1 <<< shapesOf[k]!.size)-1,a,v⟩

def listBits (x : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut w := x
  while w > 0 do
    let v := w &&& (w-1)
    out := out.push (w ^^^ v).log2
    w := v
  return out

structure Instance where
  M : Array LinkData
  g : Nat
  S : Array Nat
  rows : Array Nat
  deriving Inhabited

def instanceAt (i g : Nat) : Instance :=
  ⟨(Array.range 12).map fun j => if g.testBit j then linkData (12*i+j) else default,
    g,listBits g,digits gallery[i]! 9 12⟩

/-- Positive steps force a common block. Negative steps prohibit it. -/
structure Action where
  source : Nat
  target : Nat
  block : Nat
  positive : Bool
  deriving Inhabited

abbrev Masks := Array Nat

def cut (old s : Nat) (pos : Bool) := if pos then old &&& s else old ^^^ (old &&& s)

structure Path where
  live : Masks
  actions : Array Action
  stop : Option Nat
  deriving Inhabited

/-- Initially intersect the possible blocks for every pair of links.
Subsequent passes only revisit links that have changed. -/
def stabilize (C : Instance) (start : Masks) (queue : Nat) (first : Bool) : Path := Id.run do
  let mut L := start
  let mut moves := #[]
  let mut q := queue
  if first then
    for y in C.S do
      for z in C.S do
        if z == y then continue
        for b in C.M[y]!.blocks do
          if !b.testBit z || C.M[z]!.support[b]! != 0 then continue
          let n := cut L[y]! C.M[y]!.support[b]! false
          if n != L[y]! then
            L := L.set! y n
            moves := moves.push ⟨z,y,b,false⟩
  while q > 0 do
    let rest := q &&& (q-1)
    let i := (q ^^^ rest).log2
    q := rest
    let source := L[i]!
    if source == 0 then return ⟨L,moves,some i⟩
    for b in C.M[i]!.blocks do
      let shared := b &&& (C.g ^^^ (1 <<< i))
      if shared == 0 then continue
      let h := source &&& C.M[i]!.support[b]!
      if h != 0 && h != source then continue
      for y in listBits shared do
        let n := cut L[y]! C.M[y]!.support[b]! (h != 0)
        if n == L[y]! then continue
        L := L.set! y n
        q := q ||| (1 <<< y)
        moves := moves.push ⟨i,y,b,h != 0⟩
        if n == 0 then return ⟨L,moves,some y⟩
  return ⟨L,moves,none⟩

end LeapsInBounds.Proofs.TripleSix.Generate
