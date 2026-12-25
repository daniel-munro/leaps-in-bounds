module
public import LeapsInBounds.Proofs.B410.Slices2

@[expose] public section

namespace LeapsInBounds.Proofs.B410

theorem scan0_16 (z) (hz : z < 16) : slice12 8 10 12 21 36842030 z = true := by
  by_cases a : z < 12
  · exact scan0_12 z a
  interval_cases z <;> decide +kernel
