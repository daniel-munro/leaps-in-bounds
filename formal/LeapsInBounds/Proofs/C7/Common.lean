module

public import LeapsInBounds.Proofs.CircleInSquareBasic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace LeapsInBounds.Proofs.C7

abbrev Point := ℝ × ℝ
noncomputable def L : ℝ := 2 + Real.sqrt 3

def Fits (p : Point) : Prop := 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ L
def Far (p q : Point) : Prop := 4 < (p.1-q.1)^2 + (p.2-q.2)^2

def InHalf (right : Bool) (x : ℝ) : Prop :=
  if right then L / 2 ≤ x ∧ x ≤ L else 0 ≤ x ∧ x ≤ L / 2

def InQuarter (i j : Bool) (p : Point) : Prop := InHalf i p.1 ∧ InHalf j p.2

structure Pattern (p : Fin 7 → Point) : Prop where
  far : ∀ i j, i ≠ j → Far (p i) (p j)
  p0 : InQuarter true false (p 0)
  p1 : InQuarter true false (p 1)
  p2 : InQuarter false true (p 2)
  p3 : InQuarter false true (p 3)
  p4 : InQuarter true true (p 4)
  p5 : InQuarter true true (p 5)
  p6 : InQuarter false false (p 6)
  x01 : (p 0).1 ≤ (p 1).1
  x23 : (p 2).1 ≤ (p 3).1
  x45 : (p 4).1 ≤ (p 5).1

def Close (p q : Point) : Prop := |p.1 - q.1| ≤ 1/100 ∧ |p.2 - q.2| ≤ 1/100

def Core (p : Fin 7 → Point) : Prop :=
  Close (p 0) (2,0) ∧ Close (p 1) (L,1) ∧ Close (p 2) (0,2) ∧
  Close (p 3) (1,L) ∧ Close (p 4) (2,2) ∧ Close (p 6) (0,0)

end LeapsInBounds.Proofs.C7
