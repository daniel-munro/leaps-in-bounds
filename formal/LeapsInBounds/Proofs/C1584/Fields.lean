module
public import Init
@[expose] public section
namespace C1584.Packed
def representatives : Fin 6 → List Nat
  | 0 => [7, 7, 25, 25, 42, 42, 52, 76, 76, 82, 97, 113, 118]
  | 1 => [7, 7, 25, 25, 42, 42, 52, 76, 76, 82, 99, 113, 116]
  | 2 => [7, 7, 25, 25, 42, 42, 52, 76, 77, 82, 97, 114, 116]
  | 3 => [7, 7, 25, 25, 42, 42, 52, 76, 82, 86, 97, 108, 113]
  | 4 => [7, 7, 25, 25, 42, 44, 50, 74, 86, 92, 97, 97, 116]
  | 5 => [7, 7, 25, 25, 42, 46, 52, 76, 82, 90, 97, 97, 116]

end C1584.Packed
namespace C1584.Scan
/-- A tag gives the known common mask, and whether the total degree is seven. -/
abbrev Tag := Nat × Bool
abbrev Item := Tag × Nat

def wt (a : Nat) : Nat :=
  let b := a - ((a >>> 1) &&& 85)
  let c := (b &&& 51) + ((b >>> 2) &&& 51)
  (c + (c >>> 4)) &&& 15

def table (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if p n then (table p n) ||| (2^n) else table p n

def bits (p : Nat → Bool) := table p 256

def choices : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, d => if d = 0 then [] else
    let b := d.log2
    b :: choices n (d % (2^b))

/-- Branch on a small index so the kernel can reuse closed table entries. -/
def memo : Nat → (Nat → Nat) → Nat → Nat
  | 0, f, _ => f 0
  | n+1, f, b => if b < 2^n then memo n f b
                 else memo n (fun k => f (k+2^n)) (b-2^n)

def rowBits (r : Nat) (yes : Bool) := memo 3 (fun j => bits fun b => b.testBit j == yes) r

def room (used : List Item) (remaining : Nat) : Nat :=
  (List.range 8).foldr (fun r d =>
    let count := (used.filter fun u => u.2.testBit r).length
    if count == 7 then d &&& rowBits r false
    else if count + remaining == 7 then d &&& rowBits r true else d) (2^256-1)

def extra (t : Tag) (b : Nat) := wt t.1 + wt b - (if t.2 then 7 else 8)

def possible (t : Tag) (r : Nat) : Nat :=
  if t.2 then memo 4 (fun w => bits (fun b => w + wt b == 7)) (wt t.1)
  else memo 4 (fun w => memo 4 (fun n =>
    bits (fun b => decide (8 ≤ w + wt b) && decide (w + wt b ≤ 8 + n))) r) (wt t.1)

def same (b r : Nat) := b.testBit r == b.testBit (r+1)

def ascending (u : List Item) (b : Nat) : Prop :=
  ∀ r ∈ List.range 7, (∀ t ∈ u, same t.2 r = true) →
    b.testBit (r+1) = true → b.testBit r = true

def ties (u : List Item) : Nat :=
  (List.range 7).foldr (fun r d => if u.all (fun i => same i.2 r) then
    d &&& memo 3 (fun j => bits (fun b => !(b.testBit (j+1)) || b.testBit j)) r else d) (2^256-1)

def hits (b : Nat) := memo 8 (fun a => bits fun c => a &&& c != 0) b
def equalCost (b z : Nat) := memo 8 (fun a => memo 4 (fun u => bits fun c => u + wt (a &&& c) == 3) z) b

end C1584.Scan
