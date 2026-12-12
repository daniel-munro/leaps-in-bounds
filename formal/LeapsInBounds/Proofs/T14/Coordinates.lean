module

public import LeapsInBounds.Proofs.CircleInTriangleBasic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace LeapsInBounds.Proofs.T14

abbrev Point := Fin 3 → ℝ

/-- Lower corners of the sixteen boxes, measured in units of r.
The first ten cells point up. The last six point down. -/
def base : Fin 16 → Fin 3 → ℕ :=
  ![![0,0,3], ![0,1,2], ![0,2,1], ![0,3,0], ![1,0,2], ![1,1,1],
    ![1,2,0], ![2,0,1], ![2,1,0], ![3,0,0], ![0,0,2], ![0,1,1],
    ![0,2,0], ![1,0,1], ![1,1,0], ![2,0,0]]

def InBox (r : ℝ) (i : Fin 16) (p : Point) : Prop :=
  ∀ t, (base i t : ℝ) * r ≤ p t ∧ p t ≤ (base i t : ℝ) * r + r

def Far (r : ℝ) (p q : Point) : Prop :=
  ∃ t, r < p t - q t ∨ r < q t - p t

def Total (r : ℝ) (p : Point) : Prop := p 0 + p 1 + p 2 = 4*r

end LeapsInBounds.Proofs.T14
