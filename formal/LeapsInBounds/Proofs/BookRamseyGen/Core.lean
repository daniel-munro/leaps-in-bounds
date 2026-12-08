module

/-!
# Book Ramsey cells: computational core of the counting certificates

Pure data and Bool-valued checks, kernel-reducible (no Mathlib). It mirrors the counting model of the
argument. The soundness of each row family is proved in `RowsA.lean`, `RowsB.lean`, `Wedge.lean` and `Page.lean`.

Classes are numbered 0..k-1. A profile lists for every class its degree, its size, and optionally a fixed row
deficit r (refined classes (degree, rho)). Variables are encoded as natural numbers (`keyS`, `keyP`, `keyY`).

The method follows upstream PR 334 (tre1d, R(B_6,B_11) <= 35): degree profiles, vertex states, and integer
certificates over vertex, pair and triple counts.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen

/-- A book Ramsey cell `R(B_m, B_n) ≤ N`. Pair deficits must stay below 16 (key encoding), hence `m, n ≤ 16`. -/
class Cell where
  m : Nat
  n : Nat
  N : Nat
  m_pos : 0 < m
  n_pos : 0 < n
  m_le : m ≤ 16
  n_le : n ≤ 16

variable [Cell]

def NV : Int := (Cell.N : Int)
def CR : Nat := Cell.m - 1
def CB : Nat := Cell.n - 1

/-- Parity of the row deficit of a vertex of degree `d`: `rho ≡ CR d + CB (N - 1 - d) (mod 2)`. -/
def parBit (d : Int) : Int := ((CR : Int) * d + (CB : Int) * (NV - 1 - d)) % 2

structure Prof where
  deg : List Nat
  sz : List Nat
  rf : List (Option Nat)
deriving Repr

namespace Prof
variable (p : Prof)

def k : Nat := p.deg.length
def d (a : Nat) : Int := (p.deg.getD a 0 : Int)
def h (a : Nat) : Nat := p.sz.getD a 0
def r (a : Nat) : Option Nat := p.rf.getD a none

/-- `(cR, cB, RB, BR)` for an ordered pair `u ∈ a`, `v ∈ b` of colour `e` (1 red, 0 blue) and deficit `t`. -/
def counts (a b e t : Nat) : Int × Int × Int × Int :=
  let da := p.d a
  let db := p.d b
  if e = 1 then
    let cR : Int := (CR : Int) - t
    (cR, NV - da - db + cR, da - 1 - cR, db - 1 - cR)
  else
    let cB : Int := (CB : Int) - t
    let cR : Int := da + db + 2 - NV + cB
    (cR, cB, da - cR, db - cR)

def countsOk (a b e t : Nat) : Bool :=
  let c := p.counts a b e t
  decide (0 ≤ c.1) && decide (0 ≤ c.2.1) && decide (0 ≤ c.2.2.1) && decide (0 ≤ c.2.2.2)

def cap (a b e : Nat) : Nat :=
  let base := if e = 1 then CR else CB
  let c1 := match p.r a with | some x => min base x | none => base
  match p.r b with | some x => min c1 x | none => c1

def tvals (a b e : Nat) : List Nat :=
  (List.range (p.cap a b e + 1)).filter (fun t => p.countsOk a b e t)

/-- Row deficit of a vertex of class `a` with red-neighbour counts `s`. -/
def rho (a : Nat) (s : List Nat) : Int :=
  (List.range p.k).foldl (fun acc b =>
    let sb : Int := s.getD b 0
    let blue : Int := (p.h b : Int) - (if b = a then 1 else 0) - sb
    acc + blue * (p.d a + p.d b + (CB : Int) + 2 - NV) - sb * (p.d b - 1)) ((CR : Int) * p.d a)

def bound (a b : Nat) : Nat := p.h b - (if b = a then 1 else 0)

/-- Compositions of `n` with `i`-th part at most `bs[i]`. -/
def comps : List Nat → Nat → List (List Nat)
  | [], n => if n = 0 then [[]] else []
  | b :: bs, n => (List.range (min b n + 1)).flatMap (fun x => (comps bs (n - x)).map (x :: ·))

def stateOk (a : Nat) (s : List Nat) : Bool :=
  let x := p.rho a s
  match p.r a with
  | some r => decide (x = (r : Int))
  | none => decide (0 ≤ x) && decide (x % 2 = parBit (p.d a))

def states (a : Nat) : List (List Nat) :=
  (comps ((List.range p.k).map (p.bound a)) (p.deg.getD a 0)).filter (p.stateOk a)

/-- Red / blue neighbours of class `b` for a vertex of class `a` in state `s`. -/
def q (a : Nat) (s : List Nat) (b e : Nat) : Int :=
  if e = 1 then (s.getD b 0 : Int) else (p.bound a b : Int) - (s.getD b 0 : Int)

def triOk (a b c : Nat) : Bool :=
  decide (1 ≤ p.h a) && decide (1 ≤ p.bound a b) &&
    decide (1 ≤ p.h c - (if c = a then 1 else 0) - (if c = b then 1 else 0))

end Prof

/-! ## Variables -/

def keyS (a i : Nat) : Nat := 3 * (a * 1000000 + i)
def keyP (a b e t : Nat) : Nat := 3 * ((((a * 16 + b) * 2 + e) * 16) + t) + 1
def keyY (a b c e1 e2 e3 : Nat) : Nat :=
  3 * ((((((a * 16 + b) * 16 + c) * 2 + e1) * 2 + e2) * 2) + e3) + 2

/-! ## Rows: tags and coefficient lists -/

inductive Tag where
  | size (a : Nat)
  | pairs (a b : Nat)
  | psym (a b e t : Nat)
  | red (a b : Nat)
  | rho (a : Nat)
  | wedge (a b e1 c e2 : Nat)
  | page (a b e e1 e2 : Nat)
  | triples (a b c : Nat)
  | ysym1 (a b c e1 e2 e3 : Nat)
  | ysym2 (a b c e1 e2 e3 : Nat)
deriving Repr

namespace Prof
variable (p : Prof)

def idxStates (a : Nat) : List (Nat × List Nat) := (p.states a).zipIdx.map (fun x => (x.2, x.1))

def bits : List Nat := [0, 1]

/-- Coefficients (as `(key, coefficient)`) and right-hand side of a row. -/
def row : Tag → List (Nat × Int) × Int
  | .size a => ((p.idxStates a).map (fun x => (keyS a x.1, 1)), p.h a)
  | .pairs a b =>
      (bits.flatMap (fun e => (p.tvals a b e).map (fun t => (keyP a b e t, 1))), p.h a * p.bound a b)
  | .psym a b e t => ([(keyP a b e t, 1), (keyP b a e t, -1)], 0)
  | .red a b =>
      ((p.idxStates a).map (fun x => (keyS a x.1, (x.2.getD b 0 : Int))) ++
        (p.tvals a b 1).map (fun t => (keyP a b 1 t, -1)), 0)
  | .rho a =>
      ((p.idxStates a).map (fun x => (keyS a x.1, p.rho a x.2)) ++
        (List.range p.k).flatMap (fun b => bits.flatMap (fun e =>
          (p.tvals a b e).map (fun t => (keyP a b e t, -(t : Int))))), 0)
  | .wedge a b e1 c e2 =>
      ((p.idxStates a).map (fun x =>
          (keyS a x.1, p.q a x.2 b e1 * (p.q a x.2 c e2 - (if b = c ∧ e1 = e2 then 1 else 0)))) ++
        [(keyY a b c e1 e2 0, -1), (keyY a b c e1 e2 1, -1)], 0)
  | .page a b e e1 e2 =>
      ((p.tvals a b e).map (fun t =>
          let c := p.counts a b e t
          (keyP a b e t,
            if e1 = 1 ∧ e2 = 1 then c.1 else if e1 = 0 ∧ e2 = 0 then c.2.1
            else if e1 = 1 then c.2.2.1 else c.2.2.2)) ++
        ((List.range p.k).filter (fun c => p.triOk a b c)).map (fun c => (keyY a b c e e1 e2, -1)), 0)
  | .triples a b c =>
      (bits.flatMap (fun e1 => bits.flatMap (fun e2 => bits.map (fun e3 => (keyY a b c e1 e2 e3, 1)))),
        ((p.h a * p.bound a b * (p.h c - (if c = a then 1 else 0) - (if c = b then 1 else 0)) : Nat) : Int))
  | .ysym1 a b c e1 e2 e3 => ([(keyY a b c e1 e2 e3, 1), (keyY b a c e1 e3 e2, -1)], 0)
  | .ysym2 a b c e1 e2 e3 => ([(keyY a b c e1 e2 e3, 1), (keyY a c b e2 e1 e3, -1)], 0)

/-- Range conditions under which each row family is proved sound (`Rows*.lean`, `Wedge.lean`, `Page.lean`).
The class `a` of `red`, `rho`, `wedge` and `ysym2` needs no range check: it is the top digit of every key, and
decoding does not bound it (`cnt_keyS`, `cnt_keyP`, `cnt_keyY`). -/
def tagOk (p : Prof) : Tag → Bool
  | .size a => decide (a < p.k) && decide ((p.states a).length ≤ 1000000)
  | .pairs a b => decide (a < p.k) && decide (b < p.k)
  | .psym a b e t => decide (a < 16) && decide (b < 16) && decide (e < 2) && decide (t < 16)
  | .red a b => decide (b < p.k) && decide ((p.states a).length ≤ 1000000)
  | .rho a => decide ((p.states a).length ≤ 1000000)
  | .wedge a b e1 c e2 => decide (b < p.k) && decide (c < p.k) && decide (e1 < 2) && decide (e2 < 2) &&
      decide ((p.states a).length ≤ 1000000)
  | .page a b e e1 e2 => decide (a < p.k) && decide (b < p.k) && decide (e < 2) && decide (e1 < 2) &&
      decide (e2 < 2)
  | .triples a b c => decide (a < p.k) && decide (b < p.k) && decide (c < p.k)
  | .ysym1 a b c e1 e2 e3 => decide (a < 16) && decide (b < 16) && decide (c < 16) && decide (e1 < 2) &&
      decide (e2 < 2) && decide (e3 < 2)
  | .ysym2 _ b c e1 e2 e3 => decide (b < 16) && decide (c < 16) && decide (e1 < 2) && decide (e2 < 2) &&
      decide (e3 < 2)

/-- Default upper bound of a variable (its total count), lower bound 0. -/
def upper (key : Nat) : Nat :=
  if key % 3 = 0 then p.h (key / 3 / 1000000)
  else if key % 3 = 1 then
    let x := key / 3
    let a := x / 16 / 2 / 16
    let b := x / 16 / 2 % 16
    p.h a * p.bound a b
  else
    let x := key / 3 / 2 / 2 / 2
    let c := x % 16
    let b := x / 16 % 16
    let a := x / 16 / 16
    p.h a * p.bound a b * (p.h c - (if c = a then 1 else 0) - (if c = b then 1 else 0))

end Prof

/-! ## Farkas check -/

/-- Structural merge with fuel (kernel-reducible; the result is a permutation of the inputs for any fuel). -/
def mergeF : Nat → List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
    if x.1 ≤ y.1 then x :: mergeF f xs (y :: ys) else y :: mergeF f (x :: xs) ys

/-- Structural merge sort with fuel; soundness of the check never depends on the order. -/
def msortF : Nat → List (Nat × Int) → List (Nat × Int)
  | 0, l => l
  | f + 1, l =>
    if l.length ≤ 1 then l
    else mergeF l.length (msortF f (l.take (l.length / 2))) (msortF f (l.drop (l.length / 2)))

/-- Merge equal adjacent keys (productive: each output cell needs only bounded look-ahead). -/
def mergeKeysAux : Nat → Int → List (Nat × Int) → List (Nat × Int)
  | k, c, [] => [(k, c)]
  | k, c, (k', c') :: rest => if k = k' then mergeKeysAux k (c + c') rest else (k, c) :: mergeKeysAux k' c' rest

def mergeKeys : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (k, c) :: rest => mergeKeysAux k c rest

/-- One round of pairwise merges, and repeated rounds: recursion depth stays logarithmic. -/
def pairMerge : List (List (Nat × Int)) → List (List (Nat × Int))
  | a :: b :: rest => mergeF 100000000 a b :: pairMerge rest
  | l => l

def mergeAll : Nat → List (List (Nat × Int)) → List (Nat × Int)
  | 0, ls => ls.flatten
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | f + 1, ls => mergeAll f (pairMerge ls)

def pairSum : List Int → List Int
  | a :: b :: rest => (a + b) :: pairSum rest
  | l => l

/-- Balanced summation (kernel-friendly). -/
def sumAll : Nat → List Int → Int
  | 0, l => l.foldl (· + ·) 0
  | _ + 1, [] => 0
  | _ + 1, [x] => x
  | f + 1, l => sumAll f (pairSum l)

/-- Branch bounds: `(key, lo, hi)`, overriding the default box `[0, upper]`. -/
abbrev Bounds := List (Nat × Nat × Nat)

def boxOf (p : Prof) (bs : Bounds) (key : Nat) : Nat × Nat :=
  match bs.find? (fun x => x.1 = key) with
  | some (_, lo, hi) => (lo, hi)
  | none => (0, p.upper key)

/-- A Farkas leaf: `∑ max(c lo, c hi) < y · b` with `c = Aᵀ y`. -/
def leafOk (p : Prof) (bs : Bounds) (ys : List (Tag × Int)) : Bool :=
  let rowsL := ys.map (fun ty => (msortF 20 (p.row ty.1).1).map (fun kc => (kc.1, ty.2 * kc.2)))
  let cs := mergeKeys (mergeAll 30 rowsL)
  let rhs := sumAll 30 (ys.map (fun ty => ty.2 * (p.row ty.1).2))
  let lhs := sumAll 30 (cs.map (fun kc =>
    let bx := boxOf p bs kc.1
    max (kc.2 * (bx.1 : Int)) (kc.2 * (bx.2 : Int))))
  ys.all (fun ty => p.tagOk ty.1) && decide (lhs < rhs)

inductive Cert where
  | leaf (ys : List (Tag × Int))
  | split (key s : Nat) (le ge : Cert)
  | empty

def certOk (p : Prof) : Bounds → Cert → Bool
  | bs, .leaf ys => leafOk p bs ys
  | bs, .split key s le ge =>
      let bx := boxOf p bs key
      certOk p ((key, bx.1, min bx.2 s) :: bs) le && certOk p ((key, max bx.1 (s + 1), bx.2) :: bs) ge
  | bs, .empty => bs.any (fun x => decide (x.2.2 < x.2.1))

end LeapsInBounds.Proofs.BookRamseyGen
