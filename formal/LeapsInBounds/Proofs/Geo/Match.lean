import LeapsInBounds.Proofs.Geo.ClassThree

namespace C1584.StarTable
open ClassThree

/-- In a fixed star, every row through the center is enlarged to a
    packed row after deleting the center. -/
def Matches (a : Rows) (p : Nat) (z : Fin 13) (b : Fin 13 → Nat) (i : Nat) : Prop :=
  (b z).testBit i = true → ∃ r ∈ a, ∀ j : Fin 12,
    (b (z.succAbove j)).testBit i = true → (col r j).testBit p = true

def FitsPrivate (b : Fin 13 → Nat) : Prop :=
  ∀ z : Fin 13, ∃ p < width z, ∀ i : Fin 8, Matches (data z) p z b i.val

end C1584.StarTable
