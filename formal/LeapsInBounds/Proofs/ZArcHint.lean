import LeapsInBounds.Proofs.ZRecCheck

/-!
Certificate reconstruction for the twelve-point problem. These routines run
at elaboration time, suggesting finite lists. The proof kernel checks the
lists with Record.verify. No correctness property of this module is assumed.
-/
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Hint
open Thirteen
set_option maxRecDepth 20000
set_option maxHeartbeats 50000000

abbrev Row := List Nat
abbrev Blocks := List (Nat × Nat)

def sizes := (Array.range 4096).map weight
def wt (a : Nat) := sizes[a]!
def first (n : Nat) := n ^^^ (n &&& (n-1))

/-- Pair equal-sized parts of two successive refinements. -/
def refineCells (src dst : Nat) (groups : Blocks) : Option Blocks := do
  let mut g := []
  for (a,b) in groups do
    let c := a &&& src
    let d := b &&& dst
    if wt c != wt d then return ← none
    if c != 0 then g := (c,d) :: g
    if c != a then g := (a ^^^ c,b ^^^ d) :: g
  return g

def assign (groups : Blocks) : Nat := Id.run do
  let mut n := 0
  for (u,v) in groups do
    let mut a := u
    let mut b := v
    for _ in [:wt u] do
      n := n + (Nat.log2 (first b) <<< (4 * Nat.log2 (first a)))
      a := a &&& (a-1)
      b := b &&& (b-1)
  return n

def iso : Blocks → Blocks → Blocks → Option Nat
  | [], _, g => some (assign g)
  | (f,x)::xs, ys, g => do
    for (k,y) in ys do
      if f == k then
        if let some g' := refineCells x y g then
          if let some c := iso xs (ys.erase (k,y)) g' then return c
    none

def paintRows (L : Row) : Blocks :=
  (L.map fun a => (L.foldl (fun s z => s + (1 <<< (5 * wt (a &&& z))))
    (wt a <<< 35),a)).mergeSort fun x y => x.1 >= y.1

def key (l : Blocks) : Nat := (l.foldl (fun v p => mixHash v (hash p.1)) 0).toNat % 4096

abbrev Pool := Array (List (Nat × Blocks))

def indexRows (b : Array Row) : Pool := Id.run do
  let mut m : Pool := Array.replicate 4096 []
  for i in [:b.size] do
    let p := paintRows b[i]!
    let k := key p
    m := m.modify k ((i,p) :: ·)
  return m

def findMove (pool : Pool) (T : Row) : Nat := Id.run do
  let p := paintRows T
  for (i,t) in pool[key p]! do
    if let some c := iso t p [(4095,4095)] then return i + (c <<< 12)
  return 4095

def classes : Array Nat := Id.run do
  let mut v := Array.replicate 13 0
  for i in [:4096] do v := v.modify (wt i) (· ||| (1 <<< i))
  return v

def masks : List (Nat × Nat × Nat) := Id.run do
  let mut v := []
  for i in [:4096] do
    if wt i == 7 || wt i == 4 then
      let mut m := 1
      for j in [:12] do
        if i.testBit j then m := m ||| (m <<< (1 <<< j))
      v := (i,if wt i == 7 then 3 else 2,m) :: v
  return v

def countBits (n : Nat) : Nat := Id.run do
  let mut x := n
  let mut s := 0
  for _ in [:4096] do
    if x == 0 then break
    x := x &&& (x-1)
    s := s+1
  return s

def suggest (b : Pool) (a : Row) : Job := Id.run do
  let lo := nextMin a
  let hi := (58-spent a)/(17-a.length)
  let mut todo := 0
  for k in [lo:hi+1] do todo := todo ||| classes[k]!
  let mut bans := []
  for (v,c,m) in masks do
    if a.countP (fun z => z &&& v == z) >= c then bans := (v,m) :: bans
  let mut closed := []
  for _ in [:bans.length] do
    let mut top := (0,0,0)
    for (v,m) in bans do
      let n := countBits (m &&& todo)
      if n > top.1 then top := (n,v,m)
    if top.1 == 0 then break
    closed := top.2.1 :: closed
    todo := todo ^^^ (todo &&& top.2.2)
  let mut ys := []
  for _ in [:4096] do
    if todo == 0 then break
    ys := findMove b (Nat.log2 (first todo) :: a) :: ys
    todo := todo &&& (todo-1)
  return (0,closed,ys)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Hint
