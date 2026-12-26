module
public import LeapsInBounds.Proofs.B410.Scan

@[expose] public section

namespace LeapsInBounds.Proofs.B410

theorem scan0_8 (z) (hz : z < 8) : slice12 8 10 12 21 36842030 z = true := by
  interval_cases z <;> decide +kernel
