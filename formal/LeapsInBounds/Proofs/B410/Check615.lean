module
public import LeapsInBounds.Proofs.B410.Prune

@[expose] public section

namespace LeapsInBounds.Proofs.B410.Gram

theorem whole615 : testA 615 = true := by
  apply segments (k := 1147) (b := 7) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel

theorem whole622 : testA 622 = true := by
  apply segments (k := 72) (b := 2) (by decide)
  intro j hj
  interval_cases j <;> decide +kernel
