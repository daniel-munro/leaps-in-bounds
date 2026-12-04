module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block035 : List ℕ :=
  [224723867760, 289148377200, 357599418480, 495038306400, 632476211040, 177226454880,
   245929154400, 314380195680, 451819083600, 589256988240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block035_count : totals block035 = 241 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
