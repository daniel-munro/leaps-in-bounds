module
public import LeapsInBounds.Proofs.B410.Slices1

@[expose] public section

namespace LeapsInBounds.Proofs.B410

theorem scan0_12 (z) (hz : z < 12) : slice12 8 10 12 21 36842030 z = true := by
  by_cases a : z < 8
  · exact scan0_8 z a
  interval_cases z <;> decide +kernel
