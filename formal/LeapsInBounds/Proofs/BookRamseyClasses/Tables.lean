module
public import LeapsInBounds.Proofs.BookRamseyClasses.Sym
public meta import Lean.Elab.Term
public meta import LeapsInBounds.Proofs.BookRamseyClasses.Parse
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyClasses
open Lean Elab Term
meta section
structure PrmN where
  m : Int
  n : Int
  lo : Bool → Int
  hi : Bool → Int
def bitN (x i : Nat) : Bool := x.testBit i
def posM (a b : Nat) : Nat := if a < b then b * (b + 1) / 2 + a else a * (a + 1) / 2 + b
def conVec (p : PrmN) (t sig g : Nat) : Option (Array Int) := Id.run do
  let colS := fun u => !bitN sig (posM u u)
  let adjS := fun u x => bitN sig (posM u x)
  let u := g % 3
  let pr := [(0, 1), (0, 2), (1, 2)].getD (g % 3) (0, 0)
  let kind := g / 3
  let cntF := fun (q : Nat → Bool) => Int.ofNat ((List.range t).filter q).length
  let mut cap : Int := 0
  if kind = 0 || kind = 1 then
    if !(u < t) then return none
    let nb := cntF fun x => x != u && adjS u x
    cap := if kind = 0 then p.hi (colS u) - nb else nb - p.lo (colS u)
  else if kind = 4 || kind = 5 then
    let (a, b) := pr
    if !(a < t && b < t && adjS a b == (kind == 4)) then return none
    let c := cntF fun x => x != a && x != b && (adjS a x == (kind == 4)) && (adjS b x == (kind == 4))
    cap := (if kind = 4 then p.m else p.n) - 1 - c
  else return none
  let mut v : Array Int := #[cap]
  for e in [0:2 ^ (t + 1)] do
    let au := fun j => bitN e j
    let s : Bool :=
      if kind = 0 || kind = 1 then au u
      else if kind = 4 then au pr.1 && au pr.2
      else !au pr.1 && !au pr.2
    v := v.push (if s then (if kind = 1 then 1 else -1) else 0)
  return some v
def addOuter (Q : Array (Array Int)) (y : Int) (a b : Array Int) : Array (Array Int) := Id.run do
  let mut Q := Q
  for i in [0:a.size] do
    let c := y * a[i]!
    if c != 0 then
      let row := Q[i]!
      Q := Q.set! i #[]
      let mut row := row
      for j in [0:b.size] do
        if b[j]! != 0 then row := row.set! j (row[j]! + c * b[j]!)
      Q := Q.set! i row
  return Q
def basisV (n e : Nat) : Array Int := (Array.replicate n (0 : Int)).set! e 1
partial def readBlock (p : PrmN) (a : Array Char) (i : Nat) :
    Except String (Nat × Nat × Array (Array Int) × Nat) := do
  let (t, i) := readNat a i 0
  let (s, i) := readNat a i 0
  let (count, i) := readNat a i 0
  let n := 2 ^ (t + 1) + 1
  let mut Q : Array (Array Int) := Array.replicate n (Array.replicate n 0)
  let mut i := i
  for _ in [0:count] do
    let (h, j) := readNat a i 0
    i := j
    if h < 18 then
      let (e, j) := readNat a i 0
      let (y, j) := readNat a j 0
      i := j
      if let some g := conVec p t s h then Q := addOuter Q y (basisV n e) g
    else if h < 36 then
      let (g2, j) := readNat a i 0
      let (y, j) := readNat a j 0
      i := j
      if let some x := conVec p t s (h - 18) then
        if let some z := conVec p t s g2 then Q := addOuter Q y x z
    else if h = 37 then
      let mut v : Array Int := #[0]
      for _ in [0:2 ^ (t + 1)] do
        let (x, j) := readNat a i 0
        v := v.push (unfold x)
        i := j
      let (y, j) := readNat a i 0
      i := j
      Q := addOuter Q y v v
    else if h = 39 then
      let (g, j) := readNat a i 0
      let (nw, j) := readNat a j 0
      i := j
      let mut b : Array Int := Array.replicate n 0
      for _ in [0:nw] do
        let (e, j) := readNat a i 0
        let (y, j) := readNat a j 0
        i := j
        b := b.set! e (b[e]! + y)
      let (nh, j) := readNat a i 0
      i := j
      for _ in [0:nh] do
        let (c, j) := readNat a i 0
        let (y, j) := readNat a j 0
        i := j
        if let some z := conVec p t s c then
          for k in [0:n] do b := b.set! k (b[k]! + y * z[k]!)
      if let some x := conVec p t s g then Q := addOuter Q 1 x b
    else throw s!"item kind {h} is not supported here"
  return (t, s, Q, i)
partial def readBlocks (p : PrmN) (a : Array Char) (i : Nat)
    (acc : Array (Nat × Nat × Array (Array Int))) :
    Except String (Array (Nat × Nat × Array (Array Int))) := do
  if i ≥ a.size then return acc
  let (t, s, Q, j) ← readBlock p a i
  readBlocks p a j (acc.push (t, s, Q))
def permsM : Nat → List (List Nat)
  | 0 => [[]]
  | t + 1 => (permsM t).flatMap fun q => (List.range (t + 1)).map fun i => q.insertIdx i t
def permCM (q : List Nat) (c : Nat) : Nat := Id.run do
  let q := q.toArray
  let mut out := 0
  for i in [0:q.size] do
    for j in [0:i + 1] do
      if bitN c (posM q[i]! q[j]!) then out := out + 2 ^ (i * (i + 1) / 2 + j)
  return out
def permEM (t : Nat) (q : List Nat) (e : Nat) : Nat := Id.run do
  let mut out := 0
  let mut k := 0
  for x in q do
    if bitN e x then out := out + 2 ^ k
    k := k + 1
  if bitN e t then out := out + 2 ^ k
  return out
def litExpr (p : PrmN) (str : String) : TermElabM Expr := do
  let blocks ← match readBlocks p str.toList.toArray 0 #[] with
    | .ok b => pure b
    | .error e => throwError e
  let mut sigs : List (List Nat) := []
  let mut mats : List (List (List (List Nat) × List (List Nat))) := []
  let mut orders : List (List (List (Nat × Nat))) := []
  let mut act : List (List (List Nat)) := []
  for t in [0:5] do
    let mine := blocks.filter fun b => b.1 = t
    let ss : List Nat := (mine.map fun b => b.2.1).toList
    sigs := sigs ++ [ss]
    mats := mats ++ [(mine.map fun b =>
      let Q := b.2.2
      ((Q.map fun r => (r.map fun x => x.toNat).toList).toList,
        (Q.map fun r => (r.map fun x => (-x).toNat).toList).toList)).toList]
    let ps := permsM t
    let sa := ss.toArray
    orders := orders ++ [(List.range (2 ^ (t * (t + 1) / 2))).map fun c =>
      (ps.zipIdx.filterMap fun (q, r) => (sa.idxOf? (permCM q c)).map fun j => (r, j))]
    act := act ++ [ps.map fun q => (List.range (2 ^ (t + 1))).map fun e => permEM t q e]
  return mkApp4 (mkConst ``Lit.mk) (toExpr sigs) (toExpr mats) (toExpr orders) (toExpr act)
end
syntax (name := lit6) "lit6!" num num num num num num str : term
@[term_elab lit6]
meta def elabLit6 : TermElab := fun stx _ => do
  match stx with
  | `(lit6! $m:num $n:num $lo1:num $hi1:num $lo2:num $hi2:num $s:str) =>
    let p : PrmN := { m := m.getNat, n := n.getNat,
                      lo := fun b => if b then lo1.getNat else lo2.getNat,
                      hi := fun b => if b then hi1.getNat else hi2.getNat }
    litExpr p s.getString
  | _ => throwUnsupportedSyntax
end LeapsInBounds.Proofs.BookRamseyClasses
