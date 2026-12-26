module
public import LeapsInBounds.Proofs.B410.Check596

@[expose] public section

namespace LeapsInBounds.Proofs.B410.Gram

theorem whole592 : testA 592 = true := by
  apply segments (k := 4498) (b := 12) (by decide)
  intro j hj
  by_cases a : j < 3
  · exact first592 j a
  interval_cases j <;> decide +kernel
