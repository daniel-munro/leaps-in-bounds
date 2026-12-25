module
public import LeapsInBounds.Proofs.B410.Scan

@[expose] public section

namespace LeapsInBounds.Proofs.B410

theorem scan7_5 (z) (hz : z < 5) : slice12 10 12 12 5 232587803 z = true := by
  interval_cases z <;> decide +kernel
