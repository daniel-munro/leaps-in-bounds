module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block071 : List ℕ :=
  [1316280162880, 2411496823360, 3442288974400, 5641312225840, 7840065997360, 10039072410160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block071_count : totals block071 = 194 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
