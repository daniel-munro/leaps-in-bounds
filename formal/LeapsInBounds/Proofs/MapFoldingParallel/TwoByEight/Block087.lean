module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block087 : List ℕ :=
  [11504163496720, 8286697169680, 9317489320720, 10412705981200, 1316852553280, 2412069213760, 3442861364800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block087_count : totals block087 = 220 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
