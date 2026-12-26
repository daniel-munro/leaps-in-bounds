module
public import LeapsInBounds.Proofs.BookRamseyClasses.Cover
public meta import Lean.Elab.Term
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyClasses
open Lean
meta def perms6 : List (List Nat) :=
  let ins (a : Nat) (l : List Nat) := (List.range (l.length + 1)).map fun i => l.insertIdx i a
  (List.range 6).foldl (fun ps a => ps.flatMap (ins a)) [[]]
meta def posN (a b : Nat) : Nat := if a < b then b * (b + 1) / 2 + a else a * (a + 1) / 2 + b
meta def tables (p : List Nat) : Array (Array Nat) := Id.run do
  let mut img : Array Nat := Array.replicate 21 0
  for i in [0:6] do
    for j in [0:i + 1] do
      img := img.set! (posN i j) (posN (p.getD i 0) (p.getD j 0))
  let mut out : Array (Array Nat) := #[]
  for block in [0:3] do
    let mut t : Array Nat := Array.replicate 128 0
    for x in [1:128] do
      let k := Nat.log2 x
      t := t.set! x (Nat.lor (t[x - 2 ^ k]!) (2 ^ img[7 * block + k]!))
    out := out.push t
  return out
meta def reps6List : List Nat := Id.run do
  let ts := (perms6.map tables).toArray
  let mut seen : Array Bool := Array.replicate (2 ^ 21) false
  let mut reps : Array Nat := #[]
  for x in [0:2 ^ 21] do
    if !seen[x]! then
      reps := reps.push x
      for t in ts do
        let y := Nat.lor (Nat.lor ((t[0]!)[x % 128]!) ((t[1]!)[x / 128 % 128]!)) ((t[2]!)[x / 16384]!)
        seen := seen.set! y true
  return reps.toList
macro "reps6!" : term => do
  let l := reps6List.toArray.map fun n => (quote n : Term)
  `([$l,*])
set_option maxRecDepth 100000 in
def reps6 : List ℕ := reps6!
theorem moves6 : Moves 6 := by
  unfold Moves
  decide +kernel
theorem full6 : full 6 reps6 = true := by decide +kernel
theorem length_reps6 : reps6.length = 5096 := by decide +kernel
end LeapsInBounds.Proofs.BookRamseyClasses
