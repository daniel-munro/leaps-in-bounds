module

public import LeapsInBounds.Proofs.C16.Common

@[expose] public section
namespace LeapsInBounds.Proofs.C16

/-- Four columns of widths 700, 800, 800, 700 and five rows of height 600.
Cell i has row i / 4 and column i % 4. -/
def left (i : ℕ) : ℕ :=
  if i % 4 = 0 then 0 else if i % 4 = 1 then 700 else if i % 4 = 2 then 1500 else 2300

def right (i : ℕ) : ℕ :=
  if i % 4 = 0 then 700 else if i % 4 = 1 then 1500 else if i % 4 = 2 then 2300 else 3000

def bottom (i : ℕ) : ℕ := 600 * (i / 4)

def Box (i : ℕ) (a : Point) : Prop :=
  (left i : ℝ) ≤ a.1 ∧ a.1 ≤ (right i : ℝ) ∧ (bottom i : ℝ) ≤ a.2 ∧
  a.2 ≤ ((bottom i + 600 : ℕ) : ℝ)

def Valid (p : ℕ → Point) (s : Finset ℕ) : Prop :=
  (∀ i ∈ s, Box i (p i)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Far (p i) (p j)

def Banned (xs : List ℕ) : Prop :=
  ∀ p : ℕ → Point, ¬ Valid p xs.toFinset

end LeapsInBounds.Proofs.C16
