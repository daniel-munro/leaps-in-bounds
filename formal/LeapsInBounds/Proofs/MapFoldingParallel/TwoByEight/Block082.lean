module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block082 : List ℕ :=
  [10617817023760, 11648609174800, 4833862558480, 5929079218960, 6959871370000, 11357631554320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block082_count : totals block082 = 235 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
