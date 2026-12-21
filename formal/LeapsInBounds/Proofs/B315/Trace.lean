module

public meta import Lean.Elab.Tactic
public import LeapsInBounds.Proofs.B315.March
public meta import LeapsInBounds.Proofs.B315.March

/-!
# Proof generation for a finite walk

`makeNet` constructs implications of the form `P₁ → … → Pₖ → False`
by applying the lemmas of `March` to actual vertex expressions. A missing
premise can be negated when all others are proved. `fire` records that
proof, including a symmetry step where needed. The optional numbers in
`refute_walk` only select case splits. Each split has proofs on both sides.

The literal number is `32768*k + 256*i + 2*j + b`. The three kinds are
adjacency, equality, and membership of j in the missed set of frame i.
The bit b is one for the positive literal. Initially 0,1,2 are the ordered
roots and 3,4,5 are the opposite pages. Frame i has low page 4+2i and
forward high page 5+2i. Neither the labels nor the proof of a window
require that the walk be simple.

Long repetitive windows use a `Credit`, a function of a vertex together
with an integer lower bound on its sum. `build` adds credits, `points`
handles selected vertices and `row` proves a nonpositive upper bound
for each remaining row by case analysis. A positive lower bound on the
total then contradicts `Credit.endgame`'s hypotheses. Every bound, including
the integer arithmetic at a leaf, is checked by the kernel.
-/

public meta section

namespace LeapsInBounds.Proofs.B315.Trace
open Lean Meta Elab Tactic
set_option maxHeartbeats 0

def red (u v : Nat) := 2*(128*u+v)+1
def same (u v : Nat) := 32768 + red u v
def gap (i v : Nat) := 65536 + red i v
def flip (n : Nat) := n ^^^ 1
def blue (u v : Nat) := flip (red u v)
def ne (u v : Nat) := flip (same u v)
def fst (l : Nat) := l/256%128
def snd (l : Nat) := l/2%128
def kind (l : Nat) := l/32768
def neg (l : Nat) := l%2 == 0

structure Ground where
  a : Expr
  q : Expr
  vs : Array Expr
  triple : Array (Array Nat)

def ap (n : Name) (args : Array Expr) : Expr := mkAppN (mkConst n) args

def Ground.args (g : Ground) (l : Nat) : Array Expr :=
  match kind l with
  | 0 => #[g.a,g.vs[fst l]!,g.vs[snd l]!]
  | 1 => #[g.vs[fst l]!,g.vs[snd l]!]
  | _ => #[g.a] ++ (g.triple[fst l]!.map (fun x => g.vs[x]!)) ++ #[g.vs[snd l]!]

def Ground.typ (g : Ground) (l : Nat) : Expr :=
  ap (match kind l with
     | 0 => if neg l then ``Local.no else ``Local.yes
     | 1 => if neg l then ``Local.diff else ``Local.same
     | _ => if neg l then ``Local.away else ``Local.inside) (g.args l)

def Ground.absurd (g : Ground) (l : Nat) (fn : Expr) : Expr :=
  let name := match kind l with
    | 0 => if neg l then ``Local.negR else ``Local.posR
    | 1 => if neg l then ``Local.negE else ``Local.posE
    | _ => if neg l then ``Local.negG else ``Local.posG
  ap name ((g.args l) ++ (if kind l == 0 then #[g.q,fn] else #[fn]))

def Ground.close (g : Ground) (l : Nat) (p q : Expr) : Expr :=
  let n := match kind l with
    | 0 => ``Local.closeR
    | 1 => ``Local.closeE
    | _ => ``Local.closeG
  ap n (g.args l ++ (if neg l then #[q,p] else #[p,q]))

def Ground.swap (g : Ground) (l : Nat) (p : Expr) : Expr :=
  if kind l == 1 then
    ap (if neg l then ``Local.neSym else ``Local.eqSym) (g.args l ++ #[p])
  else
    ap (if neg l then ``Local.noSym else ``Local.yesSym) (g.args l ++ #[g.q,p])

structure Known where
  facts : Std.HashMap Nat Expr := {}
  contradiction : Option Expr := none
deriving Inhabited

def Known.has (s : Known) (l : Nat) := s.facts.contains l

def Known.add (s : Known) (g : Ground) (l : Nat) (p : Expr) : Known := Id.run do
  if s.contradiction.isSome || s.has l then return s
  if let some q := s.facts[flip l]? then return {s with contradiction := some (g.close l p q)}
  let mut m := s.facts.insert l p
  if kind l < 2 && fst l != snd l then
    let k := (kind l)*32768+(snd l)*256+(fst l)*2+l%2
    m := m.insert k (g.swap l p)
  return {facts:=m}

structure Rule where
  req : Array Nat
  pf : Expr
deriving Inhabited

/-- Apply an implication into False when at most one premise is missing. -/
def fire (g : Ground) (s : Known) (r : Rule) : Known := Id.run do
  let mut miss := r.req.size
  for i in [:r.req.size] do
    let l := r.req[i]!
    if !s.has l then
      if miss < r.req.size || s.has (flip l) then return s
      miss := i
  let mut p := r.pf
  for i in [:r.req.size] do
    p := mkApp p (if i == miss then mkBVar 0 else s.facts[r.req[i]!]!)
  if miss == r.req.size then return {s with contradiction := some p}
  let l := r.req[miss]!
  return s.add g (flip l) (g.absurd (flip l) (.lam `h (g.typ l) p .default))

structure Net where
  g : Ground
  init : Known
  rules : Array Rule

def Net.run (net : Net) (saved : Known) : Known := Id.run do
  let mut s := saved
  let mut todo := net.rules
  for _ in [:2*net.g.vs.size+10] do
    let n := s.facts.size
    let mut rem := #[]
    for r in todo do
      if r.req.any (fun i => s.has (flip i)) then continue
      s := fire net.g s r
      if s.contradiction.isSome then return s
      if !r.req.any (fun i => s.has (flip i)) then rem := rem.push r
    if n == s.facts.size then break
    todo := rem
  return s

def branch (g : Ground) (l : Nat) (p n : Expr) : Expr :=
  g.absurd l p |> fun r => mkApp n r

partial def splitSearch (net : Net) (s : Known) (seq : List Nat) : MetaM (Expr × List Nat) := do
  let s := net.run s
  if let some p := s.contradiction then return (p,seq)
  let l::rest := seq | throwError "branch information exhausted, {s.facts.size} facts"
  let g := net.g
  let side (x : Nat) (hints : List Nat) := withLocalDeclD `b (g.typ x) fun h => do
    let (e,rem) ← splitSearch net (s.add g x h) hints
    return (← mkLambdaFVars #[h] e,rem)
  let (p,tail) ← side (flip l) rest
  let (n,fin) ← side l tail
  return (branch g l p n,fin)

structure Face where
  p : Expr
  r : Array Nat
  c : Array Nat
deriving Inhabited

def vals (vs : Array Expr) (idx : Array Nat) := idx.map fun i => vs[i]!

def Face.arg (f : Face) (g : Ground) := #[g.a] ++ vals g.vs (f.r ++ f.c)

def rot (x : Array Nat) := #[x[1]!,x[2]!,x[0]!]
def Face.turn (f : Face) (g : Ground) : Face :=
  ⟨ap ``Panel.turn (f.arg g ++ #[f.p]),rot f.r,rot f.c⟩

def makeNet (a q d : Expr) (bs : List Bool) (extra : Array Expr := #[]) (skipUnique := false) :
    MetaM Net := do
  let ty ← inferType d
  let f := ty.getAppArgs[1]!
  let w := ty.getAppArgs[2]!
  let n := bs.length+1
  let vs := (Array.range (2*n+4)).map (fun i => mkApp f (mkNatLit i)) ++ extra
  let tri := (Array.range n).map fun i =>
    let k := key bs i
    #[k.x,k.y,k.z]
  let g : Ground := ⟨a,q,vs,tri⟩
  let mut s := ({} : Known)
  let mut rules := (#[] : Array Rule)
  let mut faces := (#[] : Array Face)
  let mut degrees := (#[] : Array (Nat × Expr))
  let mut lows := (#[] : Array (Nat × Expr))
  let tr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  for u in [:vs.size] do
    s := s.add g (same u u) (ap ``Local.eqRefl #[vs[u]!])
    s := s.add g (blue u u) (ap ``Local.diag #[a,q,vs[u]!])
  for i in [:n] do
    let k := key bs i
    let f0 := ap ``Local.atFrame #[a,f,w,d,mkNatLit i,tr]
    let c := #[k.X,k.Y,k.Z]
    let args := #[a] ++ vals vs (tri[i]! ++ c)
    let p := ap ``Frame.p (args.push f0)
    let face : Face := ⟨p,tri[i]!,c⟩
    faces := faces.push face
    lows := lows.push (k.Y,ap ``Frame.mid (args.push f0))
    degrees := degrees.push (k.Z,ap ``Frame.right (args.push f0))
    if i == 0 then
      degrees := degrees.push (k.X,ap ``Frame.left (args.push f0))
      for (v,name) in [(k.x,``Panel.dx),(k.y,``Panel.dy),(k.z,``Panel.dz)] do
        degrees := degrees.push (v,ap name (args.push p))
    let mut cur := face
    for _ in [:3] do
      let r := cur.r
      let c := cur.c
      let b := cur.arg g
      let m := b.push cur.p
      s := s.add g (red r[0]! r[1]!) (ap ``Local.adj m)
      s := s.add g (blue r[0]! c[0]!) (ap ``Local.opp m)
      s := s.add g (red r[0]! c[1]!) (ap ``Local.left m)
      s := s.add g (red r[0]! c[2]!) (ap ``Local.right m)
      s := s.add g (blue c[0]! c[1]!) (ap ``Local.free (b ++ #[q,cur.p]))
      for v in [:vs.size] do
        rules := rules.push ⟨#[red r[0]! v,red r[1]! v,ne r[2]! v,ne c[2]! v],
          ap ``Local.full (b ++ #[vs[v]!,q,cur.p])⟩
      cur := cur.turn g
  for (u,h) in degrees do
    for (v,l) in lows do
      s := s.add g (ne u v) (ap ``Local.grade #[a,vs[u]!,vs[v]!,h,l])
  for i in [:n] do
    let t := faces[i]!
    let r := t.r
    let c := t.c
    let A := t.arg g
    let B := #[a] ++ vals vs r
    for v in [:vs.size] do
      let b := B.push vs[v]!
      let h := A.push vs[v]!
      let m := gap i v
      rules := rules.push ⟨#[blue r[0]! v,blue r[1]! v,blue r[2]! v,flip m],ap ``Local.gap b⟩
      for j in [:3] do
        rules := rules.push ⟨#[m,red r[j]! v],ap #[``Local.off1,``Local.off2,``Local.off3][j]! b⟩
        rules := rules.push ⟨#[m,blue c[j]! v],ap #[``Local.to1,``Local.to2,``Local.to3][j]! (h.push t.p)⟩
        let req := #[red c[(j+1)%3]! v,red c[(j+2)%3]! v,ne r[j]! v,flip m]
        rules := rules.push ⟨req,ap #[``Local.cap1,``Local.cap2,``Local.cap3][j]! (h ++ #[q,t.p])⟩
      for u in [:v] do
        rules := rules.push ⟨#[gap i u,m,red u v],ap ``Local.separate (A ++ #[vs[u]!,vs[v]!,q,t.p])⟩
    if i == 0 || i+1 == n then continue
    let l := (faces[i-1]!.turn g).turn g
    let h := faces[i+1]!.turn g
    let tips := #[l.c[1]!,l.c[2]!,h.c[0]!,h.c[1]!]
    let T := vals vs tips
    let name := if bs[i-1]! then (if bs[i]! then ``matchLR else ``matchRL)
      else (if bs[i]! then ``matchLL else ``matchRR)
    let bij := ap name (A ++ T ++ #[q,t.p,l.p,h.p])
    for v in [:vs.size] do
      let m := gap i v
      let b := B.push vs[v]! ++ T
      rules := rules.push ⟨#[m] ++ tips.map (blue · v),ap ``Bij.some (b.push bij)⟩
      let mut index := 0
      for j in [:4] do
        for k in [j+1:4] do
          let name := #[``Bij.ab,``Bij.ac,``Bij.ad,``Bij.bc,``Bij.bd,``Bij.cd][index]!
          rules := rules.push ⟨#[m,red tips[j]! v,red tips[k]! v],ap name (b ++ #[q,bij])⟩
          index := index+1
      if !skipUnique then
        for u in [:v] do
          for j in [:4] do
            let name := #[``Bij.uniqueA,``Bij.uniqueB,``Bij.uniqueC,``Bij.uniqueD][j]!
            let req := #[gap i u,m,red tips[j]! u,red tips[j]! v,ne u v]
            rules := rules.push ⟨req,ap name (B ++ #[vs[u]!,vs[v]!] ++ T ++ #[bij])⟩
  for i in [:vs.size] do
    for j in [:vs.size] do
      if s.has (ne i j) || i == j then continue
      for v in [:vs.size] do
        rules := rules.push ⟨#[same i j,red i v,blue j v],ap ``Local.agree #[a,vs[i]!,vs[j]!,vs[v]!]⟩
  return ⟨g,s,rules⟩

def toBits (s : String) := s.toList.map (· == '1')

elab "refute_walk " q:ident d:ident s:str bank:str : tactic => withMainContext do
  let q ← Term.elabTerm q none
  let d ← Term.elabTerm d none
  let a := (← inferType q).getAppArgs[0]!
  let net ← makeNet a q d (toBits s.getString)
  let ns := (bank.getString.splitOn ",").filterMap String.toNat?
  let (e,_) ← splitSearch net net.init ns
  closeMainGoalUsing `refute_walk fun _ _ => pure e

abbrev Grades := Std.HashMap Nat (Nat × Expr)

def rflTrue := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

def rates (g : Ground) (d : Expr) (bs : List Bool) : MetaM Grades := do
  let ty ← inferType d
  let f := ty.getAppArgs[1]!
  let w := ty.getAppArgs[2]!
  let mut m : Grades := {}
  for i in [:bs.length+1] do
    let k := key bs i
    let f0 := ap ``Local.atFrame #[g.a,f,w,d,mkNatLit i,rflTrue]
    let args := #[g.a] ++ vals g.vs #[k.x,k.y,k.z,k.X,k.Y,k.Z]
    m := m.insert k.Y (11,ap ``Frame.mid (args.push f0))
    m := m.insert k.Z (12,ap ``Frame.right (args.push f0))
    if i == 0 then
      let p := ap ``Frame.p (args.push f0)
      m := m.insert k.X (12,ap ``Frame.left (args.push f0))
      for (v,name) in [(k.x,``Panel.dx),(k.y,``Panel.dy),(k.z,``Panel.dz)] do
        m := m.insert v (12,ap name (args.push p))
  return m

inductive Item where
  | flat (n : Int)
  | mark (x : Nat) (n : Int)
  | col (x : Nat) (n : Int)
  | cap (x y n : Nat)
  | low (x y n : Nat)
  | miss (x y : Nat)
deriving Inhabited, Repr

structure Formula where
  term : Expr
  total : Int
  eval : Known → Nat → Int × Expr

def join (a b : Formula) (g : Ground) : Formula :=
  ⟨ap ``Credit.plus #[a.term,b.term],a.total+b.total,fun s v =>
    let (k,p) := a.eval s v
    let (l,h) := b.eval s v
    (k+l,ap ``Credit.split #[a.term,b.term,g.vs[v]!,toExpr k,toExpr l,p,h])⟩

def Item.build (g : Ground) (s : Known) (m : Grades) (u : Item) : MetaM Formula := do
  let t := g.vs
  let a := g.a
  let q := g.q
  match u with
  | .flat n =>
    return ⟨ap ``Credit.flat #[toExpr n],34*n,fun _ v =>
      (n,ap ``Credit.flatRow #[toExpr n,t[v]!])⟩
  | .mark x n =>
    return ⟨ap ``Credit.mark #[t[x]!,toExpr n],n,fun h v =>
      if let some p := h.facts[same x v]? then
        (n,ap ``Credit.here #[t[x]!,t[v]!,toExpr n,p])
      else (0,ap ``Credit.there #[t[x]!,t[v]!,toExpr n,h.facts[ne x v]!])⟩
  | .col x n =>
    let (d,p) := m[x]!
    let r := #[a,t[x]!,toExpr (Int.ofNat d),toExpr n,p]
    return ⟨ap ``Credit.col r,n*d,fun h v =>
      if let some e := h.facts[red x v]? then (n,ap ``Credit.colRed (r ++ #[t[v]!,e]))
      else if let some e := h.facts[blue x v]? then (0,ap ``Credit.colBlue (r ++ #[t[v]!,e]))
      else (max n 0,ap ``Credit.colMax (r ++ #[q,t[v]!]))⟩
  | .cap x y n | .low x y n =>
    let isLow := match u with | .low .. => true | _ => false
    let c : Int := if isLow then 4 else 2
    let p := if isLow then
      ap ``Credit.lowCap #[a,q,t[x]!,t[y]!,m[x]!.2,m[y]!.2,s.facts[ne x y]!]
    else ap ``Credit.redCap #[a,q,t[x]!,t[y]!,s.facts[red x y]!]
    let r := #[a,t[x]!,t[y]!,toExpr c,mkNatLit n,p,q]
    return ⟨ap ``Credit.cap r,-(n:Int)*c,fun h v =>
      if h.has (red x v) && h.has (red y v) then
        (-(n:Int),ap ``Credit.capHit (r ++ #[t[v]!,h.facts[red x v]!,h.facts[red y v]!]))
      else (0,ap ``Credit.capSafe (r.push t[v]!))⟩
  | .miss x y =>
    let (d,p) := m[y]!
    let r := #[a,t[x]!,t[y]!,toExpr (Int.ofNat d),p,q,s.facts[ne x y]!,s.facts[blue x y]!]
    return ⟨ap ``Credit.crossMiss r,18-(d:Int),fun h v =>
      if let some e := h.facts[blue x v]? then (0,ap ``Credit.avoidFirst (r ++ #[t[v]!,e]))
      else if let some e := h.facts[red y v]? then (0,ap ``Credit.avoidSecond (r ++ #[t[v]!,e]))
      else (1,ap ``Credit.avoidSafe (r.push t[v]!))⟩

partial def build (g : Ground) (s : Known) (m : Grades) (items : List Item) : MetaM Formula := do
  match items with
  | [] => throwError "empty count"
  | [x] => x.build g s m
  | xs =>
    let (a,b) := xs.splitAt (xs.length/2)
    return join (← build g s m a) (← build g s m b) g

def tol (s : Known) (x : Nat) := if s.has x then "1" else if s.has (flip x) then "0" else "?"

def two (g : Ground) (a : Formula) (v l : Nat) (p n : Expr) : Expr :=
  let u := g.typ (flip l)
  let c := Expr.lam `f (.forallE `h u (mkConst ``False) .default) (g.absurd l (mkBVar 0)) .default
  ap ``Credit.twoRows #[a.term,g.vs[v]!,u,g.typ l,c,p,n]

def Net.trim (net : Net) (s : Known) : Net :=
  {net with rules := net.rules.filter fun r => !r.req.any (fun x => s.has (flip x))}

/-- If the obvious upper bound fails, split on an unknown incidence and propagate. -/
partial def row (net : Net) (a : Formula) (s : Known) (v : Nat) (tests : List Nat) : MetaM Expr := do
  let g := net.g
  if let some p := s.contradiction then return ap ``Credit.empty #[a.term,g.vs[v]!,p]
  let (k,h) := a.eval s v
  if k ≤ 0 then return ap ``Credit.finalRow #[a.term,g.vs[v]!,toExpr k,h,rflTrue]
  let some i := tests.find? (fun j => !s.has (red j v) && !s.has (blue j v))
    | throwError "row {v} costs {k} on {tests.map fun j => tol s (red j v)}"
  let next := net.trim s
  let side (x : Nat) := withLocalDeclD `b (g.typ x) fun p => do
    let r ← row next a (next.run (s.add g x p)) v tests
    mkLambdaFVars #[p] r
  return two g a v (red i v) (← side (blue i v)) (← side (red i v))

partial def points (net : Net) (a : Formula) (s : Known) (v : Nat) (anchors tests : List Nat)
    (extend : Known → Net → Net) : MetaM Expr := do
  let g := net.g
  let i::rest := anchors | do
    let sub := extend s (net.trim s)
    return ← row sub a (sub.run s) v tests
  if s.has (ne i v) then return ← points net a s v rest tests extend
  let n ← withLocalDeclD `b (g.typ (same i v)) fun p => do
    let h ← row {net with rules:=#[]} a s i tests
    mkLambdaFVars #[p] (ap ``Credit.atPoint #[a.term,g.vs[i]!,g.vs[v]!,p,h])
  let t ← withLocalDeclD `b (g.typ (ne i v)) fun p => do
    let h ← points net a (s.add g (ne i v) p) v rest tests extend
    mkLambdaFVars #[p] h
  return two g a v (same i v) t n

def finish (net : Net) (s : Known) (m : Grades) (items : List Item)
    (anchors tests : List Nat) (extend : Known → Net → Net := fun _ n => n) : MetaM Expr := do
  let g := net.g
  let v := g.vs.size-1
  let a ← build g s m items
  if a.total ≤ 0 then throwError "insufficient total {a.total}"
  let h ← points net a s v anchors tests extend
  return ap ``Credit.endgame #[a.term,rflTrue,← mkLambdaFVars #[g.vs[v]!] h]

def rim (n : Nat) := (List.range n).map fun i => if i == 0 then 0 else 3+2*i
def lows (n : Nat) := (List.range n).map fun i => 4+2*i

/-- Alternating case. Bound column 12 by common-neighbor indicators of
(7,10), (11,12) and (12,14), with four point corrections. The total
lower bound is 11 − 2 − 2 − 4 + 1 − 3 = 1. -/
def alt (net : Net) (s : Known) (m : Grades) : MetaM Expr := do
  let core := rim 12 ++ lows 6
  finish net s m [.col 12 1,.cap 7 10 1,.cap 11 12 1,.low 12 14 1,
    .mark 9 1,.mark 17 (-1),.mark 4 (-1),.mark 8 (-1)] core ([12,14,11,7,10] ++ core)

def limits (xs ys : List Nat) (s : Known) (net : Net) : Net := Id.run do
  let g := net.g
  let v := g.vs.size-1
  let mut rs := net.rules
  for x in xs do
    for y in xs do
      if x ≥ y || s.has (blue x y) then continue
      let a::b::_ := ys.filter (fun i => s.has (red x i) && s.has (red y i)) | continue
      let hs := #[red x a,red y a,red x b,red y b,ne a b,ne a v,ne b v]
      if !hs.all (s.has ·) then continue
      let data := #[g.a,g.q] ++ vals g.vs #[x,y,a,b,v] ++ hs.map (fun l => s.facts[l]!)
      rs := rs.push ⟨#[red x y,red x v,red y v],ap ``Credit.pageLimit data⟩
  return {net with rules:=rs}

def switch12 (net : Net) (s : Known) (m : Grades) : MetaM Expr := do
  let H := rim 12
  let L := lows 12
  let t := [.flat 4] ++ H.map (fun i => Item.col i (-1)) ++ H.map (fun i => Item.mark i 1)
  finish net s m t (H++L) (H++L) (limits L H)

def switch15 (net : Net) (s : Known) (m : Grades) : MetaM Expr := do
  let core := rim 15 ++ lows 5
  let t := [.col 4 1] ++ (core.filter (fun i => s.has (red 4 i))).map (fun i => Item.mark i (-1))
  finish net s m t core (4::core)

abbrev Solve := Net → Known → Grades → MetaM Expr

def casesAt (l : Nat) (no yes : Solve) : Solve := fun net s m => do
  let g := net.g
  let side (x : Nat) (solve : Solve) := withLocalDeclD `b (g.typ x) fun h => do
    let r := net.run (s.add g x h)
    let e ← match r.contradiction with
      | some p => pure p
      | none => solve (net.trim r) r m
    mkLambdaFVars #[h] e
  return branch g l (← side (flip l) no) (← side l yes)

def window (q d : Expr) (bs : List Bool) (solve : Solve) : MetaM Expr := do
  let a := (← inferType q).getAppArgs[0]!
  withLocalDeclD `z (mkConst ``V) fun z => do
    let net ← makeNet a q d bs #[z]
    let m ← rates net.g d bs
    let s := net.run net.init
    solve (net.trim s) s m

elab "period_count " q:ident d:ident w:str : tactic => withMainContext do
  let q ← Term.elabTerm q none
  let d ← Term.elabTerm d none
  let bs := toBits w.getString
  let solve := if bs[0]! then casesAt (red 19 37) switch12 switch15 else alt
  let e ← window q d bs solve
  closeMainGoalUsing `period_count fun _ _ => pure e

def oddRim (n : Nat) : Solve := fun net s m => do
  let k := Int.ofNat (n/2)
  let h := rim n
  let core := (1 :: h) ++ lows n
  let t := [Item.flat k,.col 1 (-k),.mark 1 (n-k)] ++
    h.map (fun i => Item.col i (-1)) ++ h.map (fun i => Item.mark i 2)
  finish net s m t core core

def twelve : Solve := fun net s m => do
  let hits := [0,9,8,16,24]
  finish {net with rules:=#[]} s m
    (.low 4 12 1 :: hits.map (fun i => Item.mark i 1)) hits []

def distinctRim : Solve := fun net s m => do
  let h := rim 13
  finish {net with rules:=#[]} s m
    (.col 1 (-1) :: h.map (fun i => Item.mark i 1)) h []

def stay (p : Expr) : Solve := fun net s m => do
  let stop : Solve := fun _ _ _ => throwError "ten-cycle survived"
  let end12 := casesAt (red 16 25) twelve twelve
  let solve := casesAt (same 0 21)
    (casesAt (same 0 23) (casesAt (same 0 25)
      (casesAt (same 0 27) distinctRim end12) (oddRim 11)) stop) (oddRim 9)
  let t := net.run (s.add net.g (ne 0 17) p)
  solve (net.trim t) t m

elab "stay_count " q:ident d:ident p:ident : tactic => withMainContext do
  let q ← Term.elabTerm q none
  let d ← Term.elabTerm d none
  let p ← Term.elabTerm p none
  let e ← window q d (List.replicate 16 false) (stay p)
  closeMainGoalUsing `stay_count fun _ _ => pure e

/-!
In the seven-cycle case label the rim hᵢ and write wᵢ for the low page
on hᵢ hᵢ₊₁. `setupSeven` chooses the two missed points seeing wᵢ₋₁ and
wᵢ₊₁, respectively, using the matching. This gives 14 matched points
in addition to the pivot, rim and seven low pages.

For a proposed red pair x,y among the 14 points, `sums` lists a relative
position d and three multisets J,K,W on the rim and low pages. Indices 0
through 6 stand for h and 7 through 13 for w. For each j in J+W use the
red cap on x,j if red, and the bound 18 − deg(j) on neighbors of x
missing j if blue. Likewise for y and K+W. For each j in W also subtract
the common-neighbor count of x,y and add deg(j) − 34. The resulting
expression has nonpositive rows. `gain` predicts how much stronger the
row bound is at each labeled point, given earlier exclusions. `pairProof`
adds these improvements as point masses and proves the tightened bound
again. The rotated and reflected exclusions then contradict the blue
bound between a matched point and the pivot.
-/

def shortBits := List.replicate 8 false
def firstOrd := 22
def extras := (List.range 14).map (· + firstOrd)
def sevenCore := 1 :: (rim 7 ++ (lows 8).tail ++ extras)

def setupSeven (q d p z : Expr) : MetaM (Net × Known × Grades) := do
  let a := (← inferType q).getAppArgs[0]!
  let ty ← inferType d
  let f := ty.getAppArgs[1]!
  let w := ty.getAppArgs[2]!
  let vs := (Array.range firstOrd).map fun i => mkApp f (mkNatLit i)
  let mut add := #[]
  let mut positions := #[]
  for i in [:14] do
    let j := i%7+1
    let k := key shortBits j
    let t := if i<7 then k.Y-2 else k.Y+2
    add := add.push (ap ``tipPoint (#[a] ++ vals vs #[k.x,k.y,k.z,t]))
    positions := positions.push (j,t)
  let net ← makeNet a q d shortBits (add.push z)
  let g := net.g
  let face (i : Nat) : Face :=
    let k := key shortBits i
    let u := ap ``Local.atFrame #[a,f,w,d,mkNatLit i,rflTrue]
    let args := #[a] ++ vals vs #[k.x,k.y,k.z,k.X,k.Y,k.Z]
    ⟨ap ``Frame.p (args.push u),#[k.x,k.y,k.z],#[k.X,k.Y,k.Z]⟩
  let mut s := net.init.add g (same 0 17) p
  for i in [:14] do
    let (j,t) := positions[i]!
    let w := face j
    let l := ((face (j-1)).turn g).turn g
    let r := (face (j+1)).turn g
    let e := if i < 7 then
      ap ``leftPoint (w.arg g ++ vals vs #[l.c[1]!,l.c[2]!] ++ #[q,w.p,l.p])
    else
      ap ``rightPoint (w.arg g ++ vals vs #[r.c[0]!,r.c[1]!] ++ #[q,w.p,r.p])
    s := s.add g (gap j (firstOrd+i)) (.proj ``And 0 e)
    s := s.add g (red t (firstOrd+i)) (.proj ``And 1 e)
  s := net.run s
  if s.contradiction.isSome then throwError "inconsistent labels"
  for x in sevenCore do
    for y in sevenCore do
      if x != y && !s.has (ne x y) then throwError "missing distinction {x} {y}"
      if x < firstOrd && !s.has (red x y) && !s.has (blue x y) then
        throwError "missing incidence {x} {y}"
  for x in extras do
    for y in extras do
      if x ≥ y || s.has (blue x y) then continue
      let u::v::w::_ := sevenCore.filter (fun i => s.has (red x i) && s.has (red y i))
        | continue
      let hs := #[red x u,red y u,red x v,red y v,ne u v,ne u w,ne v w,red x w,red y w]
      let data := #[g.a,g.q] ++ vals g.vs #[x,y,u,v,w] ++ hs.map (fun l => s.facts[l]!)
      s := s.add g (blue x y) (ap ``pointsBlue data)
  return ({net with rules:=#[]},s,← rates g d shortBits)

def rotateO (k : Nat) (refl : Bool) (i : Nat) :=
  firstOrd + (if refl then (1-i/7)*7+(k+7-i%7)%7 else (i/7)*7+(k+i)%7)

def rotateBase (k : Nat) (refl : Bool) (i : Nat) : Nat :=
  if i<7 then
    (rim 7)[if refl then (k+8-i)%7 else (k+i)%7]!
  else 6+2*(if refl then (k+14-i)%7 else (k+i)%7)

structure Weights where
  d : Nat
  j : List Nat
  k : List Nat
  w : List Nat
deriving Inhabited

def sums : List Weights := [
  ⟨2,[4,6,7],[4,6,7],[9]⟩,
  ⟨9,[4,6,7],[4,6,7],[9]⟩,
  ⟨13,[3,3,3,3,4,4,4,4,6],[1,3,3,3,3,4,4,4,4],[7,7,9,11,13,13]⟩,
  ⟨1,[0],[4],[7]⟩,
  ⟨11,[6,6,6,12],[6,6,6,13],[9,12,13]⟩,
  ⟨3,[],[12],[9]⟩]

def makeItems (s : Known) (x y : Nat) (j k w : List Nat) : List Item :=
  let term (u v : Nat) := if s.has (red u v) then Item.cap u v 1 else Item.miss u v
  let t := w.length
  [.cap x y t,.flat (-(t:Int))] ++ w.map (fun i => Item.col i 1) ++
    (j++w).map (term x) ++ (k++w).map (term y)

def Item.value (a : Nat → Int) : Item → Int
  | .flat n => n
  | .mark _ _ => 0
  | .col j n => n*a j
  | .cap i j n | .low i j n => -(n:Int)*a i*a j
  | .miss i j => a i*(1-a j)

def gain (s : Known) (x y : Nat) (items : List Item) (v : Nat) : Int := Id.run do
  let mut best : Int := 10000
  for a in [0,1] do
    for b in [0,1] do
      if s.has (if a==0 then red x v else blue x v) then continue
      if s.has (if b==0 then red y v else blue y v) then continue
      let bits (i : Nat) := if i==x then a else if i==y then b else if s.has (red i v) then 1 else 0
      best := min best (-(items.map (Item.value bits)).sum)
  return best

def pairProof (net : Net) (s : Known) (m : Grades) (x y : Nat) (j k w : List Nat) :
    MetaM Expr := do
  let g := net.g
  let l := red x y
  withLocalDeclD `pair (g.typ l) fun edge => do
    let t := s.add g l edge
    let items := makeItems t x y j k w
    let marks := sevenCore.map (fun i => (i,gain t x y items i)) |>.filter (fun u => u.2>0)
    let all := items ++ marks.map (fun i => Item.mark i.1 i.2)
    let e ← finish net t m all (marks.map Prod.fst) (x::y::w.eraseDups)
    return g.absurd (flip l) (← mkLambdaFVars #[edge] e)

def seven (net : Net) (s : Known) (m : Grades) : MetaM Expr := do
  let mut t := s
  for u in sums do
    for b in [false,true] do
      for i in [:7] do
        let x := rotateO i b 0
        let y := rotateO i b u.d
        if u.d == 3 && x != firstOrd && y != firstOrd then continue
        if t.has (blue x y) then continue
        let r := rotateBase i b
        let e ← pairProof net t m x y (u.j.map r) (u.k.map r) (u.w.map r)
        let a ← mkAuxTheorem (net.g.typ (blue x y)) e
        t := t.add net.g (blue x y) a
  let both := sevenCore.filter (fun i => t.has (blue firstOrd i) && t.has (blue 1 i))
  let items := [.miss firstOrd 1,.col 1 1,.flat (-1)] ++ both.map (fun i => Item.mark i 1)
  finish net t m items both [1,firstOrd]

elab "seven_count " q:ident d:ident p:ident : tactic => withMainContext do
  let q ← Term.elabTerm q none
  let d ← Term.elabTerm d none
  let p ← Term.elabTerm p none
  let e ← withLocalDeclD `z (mkConst ``V) fun z => do
    let (net,s,m) ← setupSeven q d p z
    seven net s m
  closeMainGoalUsing `seven_count fun _ _ => pure e

def wordList := ["0000000000000000","0001011","0010000","0010001","0011000","010010010",
  "010100","0101010101010101","01110000","0111100","1000100","1001100","10011100","101011",
  "1011000","1011001","10110110110","10111001","1011101101","1011101110","1101000","1101001",
  "11100011","111101","1111100","1111111111111111"]

partial def suffixProof (a q : Expr) (s : String) (fuel : Nat)
    (mem : IO.Ref (Std.HashMap String Expr)) : MetaM Expr := do
  if let some p := (← mem.get)[s]? then return p
  if fuel == 0 then throwError "incomplete word set at {s}"
  let bits := toBits s
  let candidate := wordList.find? fun z => s.endsWith z
  let mut t := s
  while !(wordList.any (fun u => u.startsWith t)) do
    t := (t.drop 1).toString
  t := candidate.getD t
  let p ← if s != t then do
    let z ← suffixProof a q t (fuel-1) mem
    pure (ap ``Unseen.suffix #[a,toExpr (bits.take (s.length-t.length)),toExpr (toBits t),z])
  else if candidate.isSome then do
    pure (ap (.str `LeapsInBounds.Proofs.B315 ("bad"++s)) #[a,q])
  else do
    let l ← suffixProof a q (s++"0") (fuel-1) mem
    let r ← suffixProof a q (s++"1") (fuel-1) mem
    pure (ap ``extendRight #[a,toExpr bits,l,r])
  mem.modify (·.insert s p)
  return p

elab "close_words " q:ident : tactic => withMainContext do
  let q ← Term.elabTerm q none
  let a := (← inferType q).getAppArgs[0]!
  let e ← suffixProof a q "" 100 (← IO.mkRef {})
  closeMainGoalUsing `close_words fun _ _ => pure e

end LeapsInBounds.Proofs.B315.Trace
