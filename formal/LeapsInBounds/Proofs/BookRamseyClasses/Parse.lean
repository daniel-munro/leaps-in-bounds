module
public import LeapsInBounds.Proofs.BookRamseyClasses.Items
public meta import Lean.Elab.Term
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyClasses
def itemsOf (l : List (ℕ × List Item)) : Items := fun t s =>
  ((l.find? fun x => Nat.beq x.1 (64 * s + t)).map Prod.snd).getD []
open Lean
meta def digitOf (ch : Char) : Nat :=
  let n := ch.toNat - 33
  if ch.toNat > 92 then n - 2 else if ch.toNat > 34 then n - 1 else n
meta partial def readNat (a : Array Char) (i acc : Nat) : Nat × Nat :=
  let d := digitOf (a.getD i '!')
  if d < 45 then (45 * acc + d, i + 1) else readNat a (i + 1) (45 * acc + d - 45)
meta def unfold (n : Nat) : Int := if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)
meta def intStx (v : Int) : MacroM Term :=
  if 0 ≤ v then pure (quote v.toNat) else `((-$(quote v.natAbs)))
meta def conStx (g : Nat) : MacroM Term := do
  let u := quote (g % 3)
  let pr := [(0, 1), (0, 2), (1, 2)].getD (g % 3) (0, 0)
  let a := quote pr.1
  let b := quote pr.2
  match g / 3 with
  | 0 => `(Con.deg $u)
  | 1 => `(Con.mindeg $u)
  | 2 => `(Con.rootred $u)
  | 3 => `(Con.rootblue $u)
  | 4 => `(Con.red $a $b)
  | _ => `(Con.blue $a $b)
meta def itemStx (a : Array Char) (t i : Nat) : MacroM (Term × Nat) := do
  let (h, i) := readNat a i 0
  if h < 18 then
    let (e, i) := readNat a i 0
    let (y, i) := readNat a i 0
    return (← `(Item.lin $(quote y) $(quote e) $(← conStx h)), i)
  else if h < 36 then
    let (g, i) := readNat a i 0
    let (y, i) := readNat a i 0
    return (← `(Item.prod $(quote y) $(← conStx (h - 18)) $(← conStx g)), i)
  else if h < 38 then
    let mut i := i
    let mut a0 : Int := 0
    if h = 36 then
      let (v, j) := readNat a i 0
      a0 := unfold v
      i := j
    let mut vec : Array Term := #[]
    for _ in [0:2 ^ (t + 1)] do
      let (v, j) := readNat a i 0
      vec := vec.push (← intStx (unfold v))
      i := j
    let (y, j) := readNat a i 0
    if h = 36 then
      return (← `(Item.gap $(quote y) $(← intStx a0) [$vec,*]), j)
    else
      return (← `(Item.sos $(quote y) [$vec,*]), j)
  else if h = 38 then
    let (e, i) := readNat a i 0
    let (y, i) := readNat a i 0
    return (← `(Item.size $(← intStx (unfold y)) $(quote e)), i)
  else
    let (g, i) := readNat a i 0
    let (nw, i) := readNat a i 0
    let mut i := i
    let mut w : Array Term := #[]
    for _ in [0:nw] do
      let (e, j) := readNat a i 0
      let (y, j) := readNat a j 0
      w := w.push (← `(($(quote y), $(quote e))))
      i := j
    let (nh, j) := readNat a i 0
    i := j
    let mut hs : Array Term := #[]
    for _ in [0:nh] do
      let (c, j) := readNat a i 0
      let (y, j) := readNat a j 0
      hs := hs.push (← `(($(quote y), $(← conStx c))))
      i := j
    return (← `(Item.grp $(← conStx g) [$w,*] [$hs,*]), i)
meta partial def blocksStx (a : Array Char) (i : Nat) (acc : Array Term) : MacroM (Array Term) := do
  if i ≥ a.size then return acc
  let (t, i) := readNat a i 0
  let (s, i) := readNat a i 0
  let (count, i) := readNat a i 0
  let mut items : Array Term := #[]
  let mut i := i
  for _ in [0:count] do
    let (x, j) ← itemStx a t i
    items := items.push x
    i := j
  blocksStx a i (acc.push (← `(($(quote (64 * s + t)), [$items,*]))))
macro "items!" s:str : term => do
  let blocks ← blocksStx s.getString.toList.toArray 0 #[]
  `(itemsOf [$blocks,*])
end LeapsInBounds.Proofs.BookRamseyClasses
