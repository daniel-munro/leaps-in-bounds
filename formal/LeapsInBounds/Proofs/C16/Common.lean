module

public import LeapsInBounds.Proofs.CircleInSquareBasic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace LeapsInBounds.Proofs.C16

abbrev Point := ℝ × ℝ
abbrev Grid := Fin 4 × Fin 4

def Far (a b : Point) : Prop :=
  1000000 < (a.1 - b.1)^2 + (a.2 - b.2)^2

def Separated {ι : Type} (p : ι → Point) : Prop :=
  ∀ i j, i ≠ j → Far (p i) (p j)

def Inside (a : Point) : Prop :=
  0 ≤ a.1 ∧ a.1 ≤ 3000 ∧ 0 ≤ a.2 ∧ a.2 ≤ 3000

def Tiled (p : Grid → Point) : Prop :=
  (∀ i, Inside (p i)) ∧ Separated p ∧
  (∀ i j : Grid, i.1 = j.1 → |(p i).1 - (p j).1| ≤ 600) ∧
  (∀ i j : Grid, i.2 = j.2 → |(p i).2 - (p j).2| ≤ 600)

end LeapsInBounds.Proofs.C16
