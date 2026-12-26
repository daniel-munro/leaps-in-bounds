module
public import LeapsInBounds.Proofs.B410.Scan

@[expose] public section

namespace LeapsInBounds.Proofs.B410

theorem scan4_4 (z) (hz : z < 4) : slice12 9 11 12 8 472780152 z = true := by
  interval_cases z <;> decide +kernel

theorem scan1_start : slice12 8 11 11 6 556340470 0 = true := by decide +kernel
