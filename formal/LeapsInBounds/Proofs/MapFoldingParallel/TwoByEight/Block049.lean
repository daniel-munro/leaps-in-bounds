module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block049 : List ℕ :=
  [2626126387840, 3721343048320, 10351965010000, 11447181670480, 2424063498880, 3454855649920, 4550072310400, 2625641749120,
   3720858409600, 1461957335680]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block049_count : totals block049 = 216 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
