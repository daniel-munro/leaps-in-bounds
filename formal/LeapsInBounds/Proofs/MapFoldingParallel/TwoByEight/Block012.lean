module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block012 : List ℕ :=
  [8274545099680, 9305337250720, 6087870923680, 8286624695200, 9317416846240, 10412633506720, 5061373744000, 9459150766960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block012_count : totals block012 = 233 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
