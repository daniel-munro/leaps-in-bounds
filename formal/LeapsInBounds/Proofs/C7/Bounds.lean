module

public import LeapsInBounds.Proofs.C7.Common

@[expose] public section
namespace LeapsInBounds.Proofs.C7

noncomputable def axis (p : Fin 7 → Point) (i : Fin 7) (v : Bool) : ℝ :=
  if v then (p i).2 * 10000 else (p i).1 * 10000

def Lo (p : Fin 7 → Point) (i : Fin 7) (v : Bool) (k : ℤ) := (k : ℝ) ≤ axis p i v
def Hi (p : Fin 7 → Point) (i : Fin 7) (v : Bool) (k : ℤ) := axis p i v ≤ (k : ℝ)
def Gap (p : Fin 7 → Point) (i j : Fin 7) (v : Bool) (k : ℤ) :=
  (k : ℝ) < axis p i v - axis p j v

end LeapsInBounds.Proofs.C7
