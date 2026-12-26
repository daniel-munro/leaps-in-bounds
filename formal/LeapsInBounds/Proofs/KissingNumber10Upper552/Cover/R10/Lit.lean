import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Tree
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Fast
import LeapsInBounds.Proofs.KissingNumber10Upper552.Data.DataQ
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10
open LeapsInBounds.Proofs.KissingNumber10Upper552.Cover LeapsInBounds.Proofs.KissingNumber10Upper552.Data
set_option maxRecDepth 100000
def P10 : Par := ⟨⟨136, 97, 21, 21, 21⟩, 96, 43, 0, 172, 40, 0⟩
def gc3 (Q : IPoly3) : ℕ := Q.foldl (fun a s => s.foldl (fun a r => r.foldl (fun a c => Nat.gcd a c.natAbs) a) a) 0
def dv3 (g : ℕ) (Q : IPoly3) : IPoly3 := Q.map fun s => s.map fun r => r.map (· / (g : ℤ))
/-- `Q10` evaluated by the kernel (`kq%`), its content `g10` and `Q10S = Q10 / g10` as a literal
(`Q10S_eq`: `sc3 g10 Q10S = Q10`, kernel) -/
def Q10V : IPoly3 := kq% Q10
def g10 : ℕ := lit% (gc3 Q10V)
noncomputable def Q10S : IPoly3 := lit3% (dv3 g10 Q10V)
/-- root state, checked against `rootSt P10 Q10S` by `S10_eq` -/
noncomputable def S10 : St := ⟨lit% (fr (dv3 g10 Q10V) P10.L.V P10.L.m0 P10.L.m1 P10.L.m2 P10.EX P10.NX P10.KX),
  lit% (fr DETpoly P10.L.V P10.L.m0 P10.L.m1 P10.L.m2 P10.ED P10.ND P10.KD), 0, 0, 0, 0, 0, 0⟩
def W10 : ℕ := (P10.L.m1 + 1) * (P10.L.m2 + 1) * P10.L.V
def sl (X i : ℕ) : ℕ := (X >>> (i * W10)) % 2 ^ W10
noncomputable def RQ (i : ℕ) : Bool := slabX Q10S P10.L.V P10.L.m0 P10.L.m1 P10.L.m2 P10.EX P10.NX P10.KX i == sl S10.X i &&
  slabOK Q10S P10.L.B P10.L.m0 P10.L.m1 P10.L.m2 P10.EX P10.NX P10.KX i
noncomputable def RD (i : ℕ) : Bool := slabX DETpoly P10.L.V P10.L.m0 P10.L.m1 P10.L.m2 P10.ED P10.ND P10.KD i == sl S10.D i &&
  slabOK DETpoly P10.L.B P10.L.m0 P10.L.m1 P10.L.m2 P10.ED P10.ND P10.KD i
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10
