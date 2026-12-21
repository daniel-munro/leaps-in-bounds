module

public meta import Lean.Elab.Command

/-!
A compact representation of numerical input. The generators here and in
`Weights` emit ordinary declarations. Only fixed templates and natural
numbers reach the parser. Correctness of the tables, permutations and sums
is checked by the subsequent theorems, independently of this code.

Each character carries six bits with the low bits first. The graph list
for each size t starts with its length (9 bits), then t by t adjacency
matrices. Each extension table has a dictionary of permutation codes (or
bad edge witnesses), with a 9-bit length and 4(t+1) bits per code. Each
cell has a 9-bit target and an 8-bit dictionary index. Target 0 records a
forbidden edge. The rooted permutations must fix the final vertex.
-/

public meta section
namespace LeapsInBounds.Proofs.B315.Packed
open Lean Elab Command

def data (s : String) : Nat := Id.run do
  let mut v := 0
  for c in s.toList.reverse do
    if c.isWhitespace then continue
    let x := if c.isUpper then c.toNat-65 else if c.isLower then c.toNat-71
      else if c.isDigit then c.toNat+4 else if c=='+' then 62 else 63
    v := (v <<< 6) + x
  return v

abbrev Read := StateM Nat

def bits (n : Nat) : Read Nat := do
  let z ← get
  set (z >>> n)
  return z % (1 <<< n)

def many {α : Type} (n : Nat) (p : Read α) : Read (List α) :=
  (List.range n).mapM fun _ => p

def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error e => throwError "Error in generated declaration {e}"
  | .ok stx => elabCommand stx

def vector (l : List String) := "[" ++ String.intercalate "," l ++ "]"

private def chart (r : String) : Read (Array String) := do
  let mut groups := #[]
  let mut sizes := #[0]
  for t in [1:7] do
    let n ← bits 9
    sizes := sizes.push n
    let xs ← many n (bits (t*t))
    groups := groups.push s!"def {r}{t} : List ℕ := {vector (xs.map toString)}"
  for t in [1:6] do
    let dict := (← many (← bits 9) (bits (4*(t+1)))).toArray
    let xs ← many sizes[t]! (many (2^t) do
      let target ← bits 9
      let perm ← bits 8
      return toString (target + 65536*dict[perm]!))
    let table := vector (xs.map vector)
    groups := groups.push s!"def {r}e{t} : List (List ℕ) := {table}"
  return groups

elab "sample_graphs " marked:num s:str : command => do
  let (defs,rem) := (chart (if marked.getNat==1 then "R" else "U")).run (data s.getString)
  if rem != 0 then throwError "trailing data"
  for d in defs do emit d

end LeapsInBounds.Proofs.B315.Packed
