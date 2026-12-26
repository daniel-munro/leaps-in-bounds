module
public import LeapsInBounds.Proofs.B410.Slices7

@[expose] public section

namespace LeapsInBounds.Proofs.B410

theorem scan1_6 (z) (hz : z < 6) : slice12 8 11 11 6 556340470 z = true := by
  by_cases a : z = 0
  · subst z
    exact scan1_start
  have : 0 < z := Nat.pos_of_ne_zero a
  interval_cases z <;> decide +kernel
