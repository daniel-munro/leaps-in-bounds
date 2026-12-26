module
public import LeapsInBounds.Proofs.B410.Scan

@[expose] public section

namespace LeapsInBounds.Proofs.B410

theorem scan2_2 (z) (hz : z < 2) : slice12 9 9 12 2 219151484 z = true := by
  interval_cases z <;> decide +kernel

theorem scan3_1 (z) (hz : z < 1) : slice12 9 10 11 1 1 z = true := by
  interval_cases z; decide +kernel

theorem scan5_1 (z) (hz : z < 1) : slice12 10 10 12 1 1 z = true := by
  interval_cases z; decide +kernel

theorem scan6_1 (z) (hz : z < 1) : slice12 10 11 11 1 1 z = true := by
  interval_cases z; decide +kernel

theorem scan8_1 (z) (hz : z < 1) : slice12 11 11 12 1 1 z = true := by
  interval_cases z; decide +kernel

theorem scan9_2 (z) (hz : z < 2) : slice12 12 12 12 2 342805116 z = true := by
  interval_cases z <;> decide +kernel
