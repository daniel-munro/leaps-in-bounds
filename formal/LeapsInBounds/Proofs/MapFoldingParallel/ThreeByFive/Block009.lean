module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block009 : List ℕ :=
  [636500776320, 164609135760, 233311835280, 503625290640, 641064178560, 165143909520,
   233846609040, 371284513680, 435709023120, 504160064400, 641598952320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block009_count : totals block009 = 273 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
