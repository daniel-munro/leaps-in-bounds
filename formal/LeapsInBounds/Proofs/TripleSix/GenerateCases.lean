module
public meta import Lean
public meta import LeapsInBounds.Proofs.TripleSix.GenerateLinks

public meta section
namespace LeapsInBounds.Proofs.TripleSix.Generate
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Proof search for individual pinned sets. Dropping steps irrelevant
to the final contradiction makes the generated proof terms smaller.
If any proposed trace is incorrect the kernel will reject it. -/

structure Reason where
  tree : String
  need : Masks
  deriving Inhabited

def empty : Masks := Array.replicate 12 0

def missed (rows : Array Nat) : Nat := Id.run do
  for i in [:10] do
    for j in [i+1:11] do
      for k in [j+1:12] do
        let m := (1 <<< i) + (1 <<< j) + (1 <<< k)
        if rows.all (fun b => (b &&& m) != m) then return i+16*j+256*k
  return 0

def finish (C : Instance) (L : Masks) : Reason := Id.run do
  let mut used := #[]
  let mut blocks := #[]
  let order := C.S.qsort fun i j =>
    let a := C.M[i]!.full
    let b := C.M[j]!.full
    decide (a < b ∨ (a = b ∧ i < j))
  for j in order do
    let m := C.M[j]!
    for u in shapesOf[m.k]![L[j]!.log2]! do
      let b := liftBlock m.labels u
      if !used.contains b then
        used := used.push b
        blocks := blocks.push (b + 4096*j)
  let t := if used.size == 11 then missed (C.rows ++ used) else 0
  let group := (blocks.extract 0 12).qsort fun x y => decide (x%4096 < y%4096)
  let mut need := empty
  for v in group do
    let j := v/4096
    let m := C.M[j]!
    need := need.set! j (need[j]! ||| (m.full ^^^ m.support[v%4096]!))
  return ⟨s!"(.done {t} {pack group 16})",need⟩

def explain (C : Instance) (p : Path) (result : Reason) : Reason := Id.run do
  let mut need := result.need
  let mut code := 0
  let mut len := 0
  for a in p.actions.reverse do
    let i := a.source
    let y := a.target
    let b := a.block
    let affected := if a.positive then C.M[y]!.full ^^^ C.M[y]!.support[b]! else C.M[y]!.support[b]!
    if (need[y]! &&& affected) == 0 then continue
    let cause := if a.positive then C.M[i]!.full ^^^ C.M[i]!.support[b]! else C.M[i]!.support[b]!
    need := need.set! y (cut need[y]! affected false)
    need := need.set! i (need[i]! ||| cause)
    code := (code <<< 20) + b + (i <<< 12) + (y <<< 16)
    len := len+1
  if len == 0 then return result
  return ⟨s!"(.steps {len} {code} {result.tree})",need⟩

def narrowest (C : Instance) (L : Masks) : Option Nat := Id.run do
  let mut best := none
  let mut size := 4096
  for i in C.S do
    let n := count L[i]!
    if n > 1 && n < size then
      best := some i
      size := n
  return best

partial def visit (C : Instance) (state : Masks) (queue : Nat) (first : Bool) : Reason := Id.run do
  let path := stabilize C state queue first
  if let some i := path.stop then
    return explain C path ⟨s!"(.no {i})",empty.set! i C.M[i]!.full⟩
  let L := path.live
  if let some j := narrowest C L then
    let mut out := #[]
    let mut need := empty.set! j (C.M[j]!.full ^^^ L[j]!)
    for r in listBits L[j]! do
      let sub := visit C (L.set! j (1 <<< r)) (1 <<< j) false
      if sub.need[j]! == 0 then return explain C path sub
      for k in C.S do
        if k != j then need := need.set! k (need[k]! ||| sub.need[k]!)
      out := out.push s!"(.fork {j} {r} {sub.tree} "
    let tr := String.join out.toList ++ s!"(.no {j})" ++ String.ofList (List.replicate out.size ')')
    return explain C path ⟨tr,need⟩
  return explain C path (finish C L)

def solve (i g : Nat) : Reason :=
  let C := instanceAt i g
  visit C (C.M.map LinkData.full) g true

elab "pinConflicts% " n:num s:str : command => do
  for v in digits (unpack s.getString) n.getNat 26 do
    let i := v%128
    let j := fieldAt v 7 7
    let g := v >>> 14
    let q := solve i g
    if q.need.any (· != 0) then throwError "Left an unproved restriction for case {i}, mask {g}"
    emit s!"theorem exclude{i}_{j} : Excluded {i} {g} := ⟨{q.tree}, by decide +kernel⟩"

elab "linkConflicts% " s:str : command => do
  let a := digits (unpack s.getString) 107 7
  for i in [:107] do
    let mut proof := ".nil"
    for j in (Array.range a[i]!).reverse do
      proof := s!"(.next exclude{i}_{j} {proof})"
    emit s!"theorem ruled{i} : RuledOut {i} := pin{i} {proof}"

end LeapsInBounds.Proofs.TripleSix.Generate
