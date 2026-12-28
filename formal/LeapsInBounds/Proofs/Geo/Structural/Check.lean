import LeapsInBounds.Proofs.C1584.Fields
import LeapsInBounds.Proofs.Geo.Catalog
namespace C1584.Geo.Structural
open Scan
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
abbrev Table := List (List Nat)
abbrev CList := List Item
def tr (x : Item) := x.1.1
def ins (w : Nat) : List Nat → List Nat
  | [] => [w]
  | x::xs => if w ≤ x then w::x::xs else x::ins w xs
def sortRows (l : List Nat) := l.foldr ins []
def agrees (ts : Table) (rs : List Nat) :=
  (ts.map sortRows).contains (sortRows rs)

def encodeRow (i : Nat) (cs : List Nat) :=
  cs.foldr (fun x a => 2*a + if x.testBit i then 1 else 0) 0
def project (cs : List Nat) := (List.range 8).map fun i => encodeRow i cs

def assign {α : Type} [BEq α] (ok : Nat → α → Bool) (done : List α → Bool) :
    List Nat → List α → List α → Bool
  | [],_,rev => done rev.reverse
  | z::zs,xs,rev => xs.all fun x =>
      !ok z x || assign ok done zs (xs.erase x) (x::rev)

def aligned (zs : List Nat) (ts : Table) (ds : CList) :=
  assign (fun z d => z == tr d) (fun cs => agrees ts (project (cs.map Prod.snd))) zs ds []

/- Each column base is a binary plane with the marked plane removed from
   the list. Its first seven bits refer to the fixed common rows. -/
def bases : List Nat :=
  [10922,6553,19660,1927,21202,25057,13492,21802,26137,13132,30727,11602,7777,19252]
def shared (p : Nat) := p &&& 127
def outside (p : Nat) := p >>> 7
def sub (a b : Nat) := a &&& b == a
def indices (p : Nat) := (List.range 8).filter (outside p).testBit
def atF (f : List Nat) (j : Nat) := f[j]?.getD 0
def valid (f : List Nat) := (List.range 8).all fun j => decide (atF f j < 8)
def mark : Item := ((127,true),0)
def ones := 2^256 - 1
/- Small packed caches for the masks most frequently used in the grid
   checks. The generator is untrusted. Each stored word is compared with
   the original function in the kernel. All other inputs fall back to it. -/
namespace Bank
abbrev Words := Nat × Nat
abbrev Source := Nat → Nat → Nat

open Lean in
macro "maskBank " kind:num width:num : term => do
  let k := kind.getNat
  let n := width.getNat
  let keys : List Nat := if k < 2 then
      [0,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192]
    else [0,15,51,60,85,90,102,105,150,153,165,170,195,204,240]
  let mut index : Nat := 0
  let mut data : Nat := 0
  for (b,j) in keys.zipIdx do
    index := index ||| ((j+1) <<< (5*b))
    for z in List.range n do
      let mut word : Nat := 0
      for q in List.range 256 do
        let v := C1584.Scan.wt (b &&& q) + z
        let ok := if k == 0 then b &&& q != 0
          else if k == 1 then v % 2 == 1
          else if k == 2 then v == 3
          else decide (3 ≤ v ∧ v ≤ 5)
        if ok then word := word ||| (1 <<< q)
      data := data ||| (word <<< (256*(n*j+z)))
  `(($(quote index),$(quote data)))

def slot (t : Words) (b : Nat) := (t.1 >>> (5*b)) &&& 31
def getWord (t : Words) (n b z : Nat) :=
  (t.2 >>> (256*(n*(slot t b - 1)+z))) &&& ones
def test (t : Words) (n : Nat) (f : Source) :=
  (List.range 256).all fun b =>
    slot t b == 0 || (List.range n).all fun z => getWord t n b z == f b z
def fetch (t : Words) (n : Nat) (f : Source) (b z : Nat) :=
  if b < 256 ∧ z < n then
    if slot t b == 0 then f b z else getWord t n b z
  else f b z

theorem correct {t : Words} {n : Nat} {f : Source}
    (h : test t n f = true) (b z : Nat) : fetch t n f b z = f b z := by
  unfold fetch
  split
  · rename_i bound
    split
    · rfl
    · rename_i ne
      have ok := List.all_eq_true.mp h b (List.mem_range.mpr bound.1)
      have checked := (Bool.or_eq_true_iff.mp ok).resolve_left ne
      exact eq_of_beq (List.all_eq_true.mp checked z (List.mem_range.mpr bound.2))
  · rfl

def rawOdd (b z : Nat) := memo 8 (fun p => memo 1 (fun t =>
  bits (fun q => (wt (p &&& q) + t) % 2 == 1)) z) b
def rawLoad (b z : Nat) := memo 8 (fun p => memo 3 (fun t =>
  bits (fun q => let v := wt (p &&& q) + t; decide (3 ≤ v ∧ v ≤ 5))) z) b
def rawHit (b _z : Nat) := Scan.hits b
set_option maxHeartbeats 1000000000
set_option Elab.async false
def hMask : Words := maskBank 0 1
def oMask : Words := maskBank 1 2
def eMask : Words := maskBank 2 6
def lMask : Words := maskBank 3 6
theorem hOK : test hMask 1 rawHit = true := by decide +kernel
theorem oOK : test oMask 2 rawOdd = true := by decide +kernel
theorem eOK : test eMask 6 equalCost = true := by decide +kernel
theorem lOK : test lMask 6 rawLoad = true := by decide +kernel
end Bank

def oddSet (b z : Nat) := Bank.fetch Bank.oMask 2 Bank.rawOdd b (z % 2)
def load (b z : Nat) := Bank.fetch Bank.lMask 6 Bank.rawLoad b z
def eqSet (i : Item) (a : Nat) :=
  Bank.fetch Bank.eMask 6 equalCost i.2 (wt (tr i &&& a))
def hitMask (b : Nat) := Bank.fetch Bank.hMask 1 Bank.rawHit b 0
def meet (i j : Item) (a : Nat) := tr i &&& tr j &&& a
def law (i j : Item) (a : Nat) :=
  let q := i.2 &&& j.2
  let z := meet i j a
  let parity := (ones ^^^ (eqSet i a ||| eqSet j a)) ||| oddSet q (wt z)
  if z == 0 then parity &&& hitMask q else parity

/-- Low columns alone are fixed. In each other column the available
    private masks are computed independently in these same coordinates. -/
def limits (a : Nat) : CList → Nat
  | [] => ones
  | i::is => is.foldr (fun j m => m &&& law i j a)
      (limits a is &&& load i.2 (wt (tr i &&& a)))

def privateSet (l : CList) (h : List Nat) (a : Nat) :=
  possible (a,false) (7-h.length) &&& room l h.length &&& limits a (mark::l)

def lowSet (a : Nat) : CList → Nat
  | [] => possible (a,true) 0
  | i::is => is.foldr (fun j m => m &&& oddSet (i.2 &&& j.2) (wt (meet i j a)))
      (lowSet a is &&& eqSet i a)

def grids : List Nat → CList → List CList
  | [],l => [l]
  | a::as,l => (choices 256 (lowSet a l &&& ties l)).flatMap fun b =>
      grids as (((a,true),b)::l)

def pats : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | a::as =>
    let r := pats as
    let s := r.map fun y => (y.1,a::y.2)
    if wt a == 3 then s ++ (r.map fun y => (a::y.1,y.2)) else s
def roster (zs : List Nat) :=
  ((pats zs).filter fun y => decide (y.2.length ≤ 7)).eraseDups

def starts (zs : List Nat) := (roster zs).flatMap fun p =>
  (grids p.1 []).map fun l => (l,p.2)

def amount (i j : Item) := wt (tr i &&& tr j) + wt (i.2 &&& j.2)
def count3 (i j k : Item) := wt (meet i j (tr k)) + wt (i.2 &&& j.2 &&& k.2)

/- A rectangle is a list of domains, one per column occurrence. No
   two labels, even labels with the same common trace, are merged. -/
def seed (l : CList) (hs : List Nat) : CList :=
  let ds := l.map fun i => (i.1,2^i.2)
  let rest := hs.reverse.map fun a => ((a,false),privateSet l hs a)
  ds ++ rest.modify 0 (fun d => (d.1,d.2 &&& ties l))

def masks (d : Item) := choices 256 d.2
def toggle (ds : CList) (i m : Nat) :=
  ds.modify i fun d => (d.1,d.2 &&& m)
def badRow (ds : CList) (r : Nat) :=
  decide (r < 8) &&
    ((ds.filter (fun d => d.2 &&& rowBits r false == 0)).length > 7 ||
     (ds.filter (fun d => d.2 &&& rowBits r true != 0)).length < 7)
def least (d : Item) := (masks d).foldr (fun b m => min (wt b) m) 9
def upper (d : Item) := (masks d).foldr (· ||| ·) 0
def absent (a b c : Item) :=
  tr a &&& (tr b &&& tr c) == 0 && upper a &&& upper b &&& upper c == 0
def clashes (a b c : Item) := a.1.2 &&
  (masks a).all fun m => (masks b).all fun n => (masks c).all fun t =>
    let i := (a.1,m)
    let j := (b.1,n)
    let k := (c.1,t)
    amount i j == 3 && amount i k == 3 && count3 i j k % 2 != 1

def onThree (ds : CList) (i j k : Nat) (ok : Item → Item → Item → Bool) :=
  ds[i]?.any fun a => ds[j]?.any fun b => ds[k]?.any fun c => ok a b c

def containsAll (s : List Nat) (f : List Nat) :=
  s.foldr (fun j m => m &&& rowBits (atF f j) true) ones
def planesAt (f : List Nat) (a : Nat) :=
  bases.foldr (fun p m =>
    if sub (shared p) a then m ||| containsAll (indices p) f else m) 0
def ordinaryBox (f : List Nat) (d : Item) :=
  sub d.2 (planesAt f (tr d))
def pointwise : CList → List Nat → Bool
  | [],[] => true
  | d::ds,b::bs => sub d.2 (containsAll ((List.range 8).filter b.testBit) (List.range 8)) &&
      pointwise ds bs
  | _,_ => false
def drawRows (ds : CList) (bs : List Nat) := ds.zipWith (fun d b => (d.1,b)) bs

inductive Plan where
  | empty (i : Nat)
  | cut (i m : Nat) (yes no : Plan)
  | row (r : Nat)
  | sum
  | miss (i j k : Nat)
  | par (i j k : Nat)
  | plain (f : List Nat)
  | draw (f bs : List Nat)

def check (zs : List Nat) (ts : Table) : Plan → CList → Bool
  | .empty i,ds => ds[i]?.any (fun d => d.2 == 0)
  | .cut i m y n,ds => check zs ts y (toggle ds i m) && check zs ts n (toggle ds i (ones ^^^ m))
  | .row r,ds => badRow ds r
  | .sum,ds => decide (56 < (ds.map least).sum)
  | .miss i j k,ds => onThree ds i j k absent
  | .par i j k,ds => onThree ds i j k clashes
  | .plain f,ds => valid f && ds.all (ordinaryBox f)
  | .draw f bs,ds => valid f && (ds.filter (fun d => !ordinaryBox f d)).length ≤ 1 &&
      pointwise ds bs && aligned zs ts (drawRows ds bs)

def checkList (zs : List Nat) (ts : Table) : List Plan → List (CList × List Nat) → Bool
  | [],[] => true
  | p::ps,(l,h)::xs => check zs ts p (seed l h) && checkList zs ts ps xs
  | _,_ => false

end C1584.Geo.Structural
