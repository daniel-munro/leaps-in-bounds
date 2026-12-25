import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Poly
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Pack
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
def coef (Q : IPoly3) (i j k : ℕ) : ℤ := ((Q.getD i []).getD j []).getD k 0
def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumZ f n + f n
def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n
def Wt (m i j : ℕ) : ℕ := if j ≤ i then fact i * fact (m - j) / fact (i - j) else 0
def T1 (Q : IPoly3) (m0 : ℕ) (i' j k : ℕ) : ℤ := sumZ (fun i => (Wt m0 i' i : ℤ) * coef Q i j k) (m0 + 1)
def T2 (Q : IPoly3) (m0 m1 : ℕ) (i' j' k : ℕ) : ℤ := sumZ (fun j => (Wt m1 j' j : ℤ) * T1 Q m0 i' j k) (m1 + 1)
def T3 (Q : IPoly3) (m0 m1 m2 : ℕ) (i' j' k' : ℕ) : ℤ := sumZ (fun k => (Wt m2 k' k : ℤ) * T2 Q m0 m1 i' j' k) (m2 + 1)
def ceilDiv (x : ℤ) (d : ℕ) : ℤ := -((-x) / (d : ℤ))
def rfI (Q : IPoly3) (m0 m1 m2 E N K : ℕ) (i j k : ℕ) : ℤ :=
  (K : ℤ) + ceilDiv (T3 Q m0 m1 m2 i j k * 2 ^ E) (fact m0 * fact m1 * fact m2 * 2 ^ N)
def prow (V : ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, c + 1 => g s + (prow V g (s + 1) c <<< V)
def allB (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allB p n && p n
def slabX (Q : IPoly3) (V m0 m1 m2 E N K i : ℕ) : ℕ :=
  prow ((m2 + 1) * V) (fun j => prow V (fun k => (rfI Q m0 m1 m2 E N K i j k).toNat) 0 (m2 + 1)) 0 (m1 + 1)
def slabOK (Q : IPoly3) (B m0 m1 m2 E N K i : ℕ) : Bool :=
  allB (fun j => allB (fun k =>
    decide (0 ≤ rfI Q m0 m1 m2 E N K i j k) && decide (rfI Q m0 m1 m2 E N K i j k < 2 ^ B)) (m2 + 1)) (m1 + 1)
def rootX (Q : IPoly3) (V m0 m1 m2 E N K : ℕ) : ℕ :=
  prow ((m1 + 1) * (m2 + 1) * V) (fun i => slabX Q V m0 m1 m2 E N K i) 0 (m0 + 1)
def shapeOK (Q : IPoly3) (m0 m1 m2 : ℕ) : Bool :=
  decide (Q.length ≤ m0 + 1) && Q.all (fun r => decide (r.length ≤ m1 + 1) && r.all (fun c => decide (c.length ≤ m2 + 1)))
def DETpoly : IPoly3 :=
  [ [[-4, 8, -4], [8, -8], [-4]],
    [[8, -8], [-8, 16]],
    [[-4]] ]
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
