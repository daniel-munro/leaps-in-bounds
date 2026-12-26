module
public import LeapsInBounds.Proofs.B410.Prune

@[expose] public section

namespace LeapsInBounds.Proofs.B410.Gram

theorem first592 : ∀ j < 3, segment 592 4498 12 j = true := by
  intro j hj
  interval_cases j <;> decide +kernel

theorem whole596_601 : testA 596 = true ∧ testA 601 = true := by
  constructor
  · apply segments (k := 4288) (b := 2) (by decide)
    intro j hj
    interval_cases j <;> decide +kernel
  · apply segments (k := 3378) (b := 3) (by decide)
    intro j hj
    interval_cases j <;> decide +kernel
