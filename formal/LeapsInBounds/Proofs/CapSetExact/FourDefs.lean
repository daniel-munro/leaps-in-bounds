import LeapsInBounds.Proofs.CapSetExact.Correspondence
import Mathlib.Data.Fin.VecNotation

namespace LeapsInBounds.Proofs.CapSetExact.Internal.Four
open LeapsInBounds.CapSet Finset

/-- Projective normals in pivot order, with 27, 9, 3, and 1 choices respectively. -/
def level (d : Fin 40) (p : Point 4) : ZMod 3 :=
  if d < 27 then p 0 + (d.val % 3 : ℕ) * p 1 + (d.val / 3 % 3 : ℕ) * p 2 + (d.val / 9 : ℕ) * p 3
  else if d < 36 then p 1 + ((d.val - 27) % 3 : ℕ) * p 2 + ((d.val - 27) / 3 : ℕ) * p 3
  else if d < 39 then p 2 + ((d.val - 36 : ℕ) : ZMod 3) * p 3 else p 3

/-- The hyperplane section of a board set. -/
def slice (s : Finset (Point 4)) (d : Fin 40) (t : ZMod 3) := s.filter (level d · = t)

/-- The first slice is the nine-point paraboloid from the dimension-three witness. -/
abbrev paraboloid : ℕ := 113286145

/-- B and C are the two other layers when A is the paraboloid; a choice in C restricts B. -/
def Compatible (b c : Finset (Point 3)) : Prop :=
  ∀ x ∈ c, ∀ y ∈ b, -(x+y) ∉ points 3 paraboloid

end LeapsInBounds.Proofs.CapSetExact.Internal.Four
