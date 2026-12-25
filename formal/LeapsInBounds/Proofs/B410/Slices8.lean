module
public import LeapsInBounds.Proofs.B410.Slices7

@[expose] public section

namespace LeapsInBounds.Proofs.B410

theorem scan4_8 (z) (hz : z < 8) : slice12 9 11 12 8 472780152 z = true := by
  by_cases a : z < 4
  · exact scan4_4 z a
  interval_cases z <;> decide +kernel
