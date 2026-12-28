import LeapsInBounds.Proofs.Geo.Catalog
import Mathlib.Data.Fin.SuccPred

/-! Build the packed star table from the template rows. Each variable row
uses one digit of a mixed-radix index. Rows that can acquire the center
are always retained. CatalogTest checks the resulting overestimate. -/
namespace C1584.StarTable.Produce
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
abbrev Template := List (List Nat)

def options (z : Fin 13) (r : Nat) :=
  if r.testBit z.val then expand r else if (expand r).length == 1 then [0] else [r]

def size (t : Template) := (t.map List.length).prod

def mask (j w : Nat) (rs : List Nat) :=
  rs.foldr (fun r m => ((if r.testBit j then ones w else 0) ||| (m <<< w))) 0

def bits (t : Template) (i j : Nat) :=
  let w := size (t.drop (i+1))
  let rs := t[i]?.getD []
  tile (w * rs.length) (size (t.take i)) (mask j w rs)

def widths (ts : List Template) := (ts.map size).sum

def packed (ts : List Template) (i j : Nat) :=
  ts.foldr (fun t m => bits t i j ||| (m <<< size t)) 0

def prep (z : Fin 13) (ts : List (List Nat)) := ts.map (List.map (options z))

def encode (a : List Nat) (z : Fin 13) (ts : List (List Nat)) : Rows :=
  let cs := prep z ts
  let field := vs.map (fun j => (z.succAbove j).val)
  let sh := (List.range 7).filter (fun i => (a[z.val]?.getD 0).testBit i)
  (sh.map (fun i => (field.map fun j =>
      if (a[j]?.getD 0).testBit i then ones (widths cs) else 0).toArray)) ++
    (List.range 8).map fun i => (field.map (packed cs i)).toArray

end C1584.StarTable.Produce
