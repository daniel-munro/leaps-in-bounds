module

public meta import LeapsInBounds.Proofs.B315.Packed

/-!
This generates the integer combinations used by the four preliminary
bounds and the six groups in the proof of the full edge. For each group
`eval%` suggests an evaluated packet. We prove equality to the original
formula by kernel reduction before using it. Every summand is an instance
of a general counting or positivity lemma in `Costs`.

`weight_rows` takes the group number, then numerical data using `Packed`.
The first bit sets d = 10 or 11. A weight has its bit count in six bits
followed by that many bits. Each coordinate has a two-bit tag for zero,
2^d, −2^d or an explicit (d+1)-bit number biased by 2^d. Fields in order

* Five-point rows (7-bit count, 7-bit index), then two lists with 4-bit
  lengths. A page uses two 3-bit vertices and a weight. A degree uses a
  3-bit vertex, an upper/lower bit and a weight.
* Four-point squares (5-bit count, 5-bit index), then a 6-bit length and
  pairs of a weight with a 16-coordinate vector.
* Mass terms (5-bit count), with 5-bit index, 9-bit threshold, sign, weight.
* Three-point local squares (3-bit count, 3-bit index), then a 7-bit length,
  two 2-bit vertices, a weight and eight coordinates per entry.

Only numerical fields can vary the generated expressions. No hints about
arithmetic or sign are accepted without proof.
-/
public meta section
namespace LeapsInBounds.Proofs.B315.Packed
open Lean Elab Command

def weight : Read Nat := do bits (← bits 6)

def coeff (d count : Nat) : Read Nat := do
  let mut v := 0
  let m := 2^d
  for i in [:count] do
    let val ← match ← bits 2 with
      | 0 => pure 32768
      | 1 => pure (32768+m)
      | 2 => pure (32768-m)
      | _ => pure (32768-m+(← bits (d+1)))
    v := v + (val <<< (16*i))
  return v

def vecs (d n : Nat) : Read String := do
  let xs ← many (← bits 6) do
    let a ← weight
    let b ← coeff d n
    return s!"({a},{b})"
  return vector xs

private structure Task where
  name : String
  band : String
  special : String := ""
  marked : Bool := true
  finish : Bool := true

private def task (n : Nat) : Task :=
  match n with
  | 0 => { name := "Below", band := "0,33,0,8" }
  | 1 => { name := "Above", band := "0,33,14,33" }
  | 2 => { name := "Global", band := "0,33,0,33", marked := false, special := "416 ≤ mass A" }
  | 3 => { name := "Nine", band := "9,13,9,9", special := "410 ≤ mass A" }
  | 4 => { name := "BridgeU", band := "9,13,9,13", marked := false, finish := false }
  | d => { name := s!"Bridge{d}", band := s!"9,13,{d},{d}", special := "Range A", finish := false }

private structure Block where
  defs : List String
  expr : String
  rule : String
  size : Nat
deriving Inhabited

private def blocks (o : Task) (p : String) : Read (Array Block) := do
  let d := 10 + (← bits 1)
  let f := o.name
  let mut out := #[]
  for _ in [:← bits 7] do
    let i ← bits 7
    let cs ← many (← bits 4) do
      let a ← bits 3
      let b ← bits 3
      let v ← weight
      return s!"⟨{a},{b},{v}⟩"
    let ds ← many (← bits 4) do
      let a ← bits 3
      let b ← bits 1
      let v ← weight
      return s!"⟨{a},{b==1},{v}⟩"
    let c := s!"{f}C{i}"
    let e := s!"{f}D{i}"
    out := out.push ⟨[s!"def {c} : List Cap := {vector cs}",s!"def {e} : List TestD := {vector ds}"],
      s!"(basicPack 5 {p}5 {p}e5 {f}Band {i} {c} {e})",
      s!"(basics_ok h b {p}stage5 (i:={i}) (by decide) {c} {e} (by decide) (by decide))",1⟩
  for _ in [:← bits 5] do
    let i ← bits 5
    let c := s!"{f}W{i}"
    let v ← vecs d 16
    out := out.push ⟨[s!"def {c} : List (ℕ × ℕ) := {v}"],
      s!"(squares 4 {p}e4 {p}e5 {i} {c})",
      s!"(square_ok h {p}stage4 {p}stage5 (i:={i}) (by decide) {c})",8⟩
  for _ in [:← bits 5] do
    let i ← bits 5
    let n ← bits 9
    let u ← bits 1
    let a ← weight
    let h := if o.finish then "t" else if u==1 then "t.upper" else "(mass_low h)"
    let w := s!"{n} {u==1} {a}"
    out := out.push ⟨[],s!"(mpack 4 {p}4 {p}e4 {p}e5 {i} {w})",
      s!"(mass_ok h {p}stage4 {p}stage5 (i:={i}) (by decide) {w} {h})",8⟩
  for _ in [:← bits 3] do
    let i ← bits 3
    let xs ← many (← bits 7) do
      let a ← bits 2
      let b ← bits 2
      let w ← weight
      let v ← coeff d 8
      return s!"(⟨{a},{b},{w}⟩,{v})"
    let c := s!"{f}L{i}"
    out := out.push ⟨[s!"def {c} : List (Cap × ℕ) := {vector xs}"],
      s!"(triplePack 3 {p}e4 {p}e5 ({p}e3[{i}]?.getD []) (localSum 34 3 2 14 (get {p}3 {i}) {c}))",
      s!"(local_term h {p}stage3 {p}stage4 {p}stage5 (i:={i}) (by decide) {c} (by decide))",20⟩
  return out

private partial def tree (op : String) (xs : List String) : String :=
  match xs with
  | [] => ""
  | [s] => s
  | a =>
    let (l,r) := a.splitAt (a.length/2)
    s!"({op} {tree op l} {tree op r})"

private def build (o : Task) (s : String) : CommandElabM Unit := do
  let p := if o.marked then "R" else "U"
  let u := if o.marked then "S" else "univ"
  let (xs,rest) := (blocks o p).run (data s)
  if rest != 0 then throwError "excess data"
  let f := o.name
  emit s!"def {f}Band : Band := ⟨{o.band}⟩"
  let params := "{A : M} " ++ (if o.marked then "{S : Finset V} " else "") ++
    s!"(h : Avoid A) (b : Within A {u} {f}Band)" ++
    (if o.special.isEmpty then "" else s!" (t : {o.special})")
  let arg := if o.special.isEmpty then "h b" else "h b t"
  let typ := s!"Nonpos (F A {u} 6 {p}6)"
  let mut size := 0
  let mut terms := #[]
  let mut proofs := #[]
  let mut done := #[]
  for i in [:xs.size] do
    let v := xs[i]!
    for e in v.defs do emit e
    terms := terms.push v.expr
    proofs := proofs.push v.rule
    size := size+v.size
    if size < 19 && i+1 < xs.size && xs[i+1]!.size < 20 then continue
    let c := s!"{f}P{done.size}"
    emit s!"def {c}raw : Packet := {tree "plus" terms.toList}"
    emit s!"def {c} : Packet := fromPair (eval% toPair {c}raw)"
    emit (s!"theorem {c}_ok {params} : {typ} {c} := by\n" ++
      s!"  have eq : {c}raw = {c} := by decide +kernel\n  rw [←eq]\n" ++
      s!"  exact {tree "Nonpos.plus" proofs.toList}")
    done := done.push c
    terms := #[]
    proofs := #[]
    size := 0
  let proof := tree "Nonpos.plus" (done.toList.map fun c => s!"({c}_ok {arg})")
  emit s!"def {f}basis : Packet := {tree "plus" done.toList}"
  emit s!"theorem {f}basis_ok {params} : {typ} {f}basis := {proof}"
  if o.finish then
    emit (s!"theorem {f}absurd {params} (ne : ({u} : Finset V).Nonempty) : False :=\n" ++
      s!"  conclude ({f}basis_ok {arg}) (Fnn _ _ _ _) (by simp [F]) (by decide) " ++
      s!"({p}sample h ne) (by decide +kernel)")

elab "weight_rows " id:num s:str : command => build (task id.getNat) s.getString

end LeapsInBounds.Proofs.B315.Packed
