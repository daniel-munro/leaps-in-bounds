module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block002 : List ℕ :=
  [1727706597280, 2822923257760, 7220683442080, 2488151808160, 3583368468640, 4614160619680, 6812914391200, 3595448064160,
   4626240215200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block002_count : totals block002 = 214 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
