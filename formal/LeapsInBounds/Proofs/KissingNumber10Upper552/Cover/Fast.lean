import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.RootDefs
/-! Elaboration-time helpers. They only build terms; every use is checked by the kernel. -/
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
open Lean Elab Term Meta
/-- the value of `t : ℕ`, computed at elaboration time (compiled code) and inserted as a literal -/
elab "lit% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``Nat))
  return mkRawNatLit (← unsafe evalExpr Nat (mkConst ``Nat) e)
def iE (i : Int) : Expr := match i with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
def lE (t : Expr) (l : List Expr) : Expr :=
  l.foldr (mkApp3 (mkConst ``List.cons [.zero]) t) (mkApp (mkConst ``List.nil [.zero]) t)
def p3E (v : List (List (List Int))) : Expr :=
  let L := fun t => mkApp (mkConst ``List [.zero]) t
  lE (L (L (mkConst ``Int))) (v.map fun s => lE (L (mkConst ``Int)) (s.map fun r => lE (mkConst ``Int) (r.map iE)))
/-- `lit3% t`, `lit1% t`: the value of a polynomial (compiled code), as an explicit list term -/
elab "lit3% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``IPoly3))
  return p3E (← unsafe evalExpr (List (List (List Int))) (mkConst ``IPoly3) e)
elab "lit1% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``IPoly1))
  return lE (mkConst ``Int) ((← unsafe evalExpr (List Int) (mkConst ``IPoly1) e).map iE)
/-- `kn% t`: the value of `t : ℕ` computed by the kernel (`Kernel.whnf`), as a literal -/
elab "kn% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``Nat))
  match Kernel.whnf (← getEnv) {} e with
  | .ok (.lit (.natVal n)) => return mkRawNatLit n
  | _ => throwError "kn%: no literal"
def zz (c : ℤ) : ℕ := if c < 0 then 2 * c.natAbs - 1 else 2 * c.natAbs
def pk (w : ℕ) (l : List ℕ) : ℕ := l.foldr (fun c a => c + (a <<< w)) 0
def shp (Q : IPoly3) : ℕ := pk 16 (Q.length :: (Q.map fun s => s.length :: s.map List.length).flatten)
def cf (w : ℕ) (Q : IPoly3) : ℕ := pk (484 * w) (Q.map fun s => pk (22 * w) (s.map fun r => pk w (r.map zz)))
/-- `kq% t`: the value of a polynomial `t` (rows ≤ 22 entries of < 768 bits, ≤ 22 rows per slab), computed by the
kernel (`Kernel.whnf` of two packed numbers), as an explicit list term -/
elab "kq% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``IPoly3))
  let red := fun (x : Expr) => do
    match Kernel.whnf (← getEnv) {} x with
    | .ok (.lit (.natVal n)) => pure n
    | _ => throwError "kq%: no literal"
  let w := 768
  let s ← red (mkApp (mkConst ``shp) e)
  let c ← red (mkApp2 (mkConst ``cf) (mkRawNatLit w) e)
  let fld := fun (x i b : ℕ) => (x >>> (i * b)) % 2 ^ b
  let uz := fun (n : ℕ) => if n % 2 = 1 then -(((n + 1) / 2 : ℕ) : ℤ) else ((n / 2 : ℕ) : ℤ)
  let mut p := 1
  let mut v : Array (List (List ℤ)) := #[]
  for i in [0:fld s 0 16] do
    let n1 := fld s p 16; p := p + 1
    let sl := fld c i (484 * w)
    let mut rs : Array (List ℤ) := #[]
    for j in [0:n1] do
      let n2 := fld s p 16; p := p + 1
      let r := fld sl j (22 * w)
      rs := rs.push ((List.range n2).map fun k => uz (fld r k w))
    v := v.push rs.toList
  return p3E v.toList
open Lean Elab Command in
/-- `ck a b`: theorems `cK : C K = true` (kernel) for `a ≤ K < b`, and `ma : ∀ k, a ≤ k → k < b → C k = true` -/
elab "ck " a:num b:num : command => do
  let (a, b) := (a.getNat, b.getNat)
  let c := fun k => mkIdent (.mkSimple s!"c{k}")
  let n := fun k => Syntax.mkNumLit (toString k)
  let mut t ← `($(mkIdent `r1) $(c a))
  for k in [a:b] do
    elabCommand (← `(theorem $(c k) : $(mkIdent `C) $(n k) = true := by decide +kernel))
    if k > a then t ← `($(mkIdent `rj) $t ($(mkIdent `r1) $(c k)))
  elabCommand (← `(theorem $(mkIdent (.mkSimple s!"m{a}")) : ∀ k, $(n a) ≤ k → k < $(n b) → $(mkIdent `C) k = true := $t))
/-- fast `rootX` (used only inside `lit%`) -/
def fr (Q : IPoly3) (V m0 m1 m2 E N K : ℕ) : ℕ := Id.run do
  let n0 := m0 + 1; let n1 := m1 + 1; let n2 := m2 + 1; let F := n0 * n1 * n2
  let w := fun m => (List.range ((m + 1) * (m + 1))).toArray.map fun p => (Wt m (p / (m + 1)) (p % (m + 1)) : ℤ)
  let w0 := w m0; let w1 := w m1; let w2 := w m2
  let r := (List.range F).toArray
  let A := r.map fun p => coef Q (p / (n1 * n2)) (p / n2 % n1) (p % n2)
  let A := r.map fun p => sumZ (fun i => w0[p / (n1 * n2) * n0 + i]! * A[(i * n1 + p / n2 % n1) * n2 + p % n2]!) n0
  let A := r.map fun p => sumZ (fun j => w1[p / n2 % n1 * n1 + j]! * A[(p / (n1 * n2) * n1 + j) * n2 + p % n2]!) n1
  let A := r.map fun p => sumZ (fun k => w2[p % n2 * n2 + k]! * A[p / n2 * n2 + k]!) n2
  let D := fact m0 * fact m1 * fact m2 * 2 ^ N
  let mut x := 0
  for p in (List.range F).reverse do
    x := (x <<< V) + ((K : ℤ) + ceilDiv (A[p]! * 2 ^ E) D).toNat
  return x
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
