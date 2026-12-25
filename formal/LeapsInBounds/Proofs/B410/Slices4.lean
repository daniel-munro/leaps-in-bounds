module
public import LeapsInBounds.Proofs.B410.Slices3

@[expose] public section

namespace LeapsInBounds.Proofs.B410

theorem scan0_21 (z) (hz : z < 21) : slice12 8 10 12 21 36842030 z = true := by
  by_cases a : z < 16
  · exact scan0_16 z a
  interval_cases z <;> decide +kernel
