module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block009 : List ℕ :=
  [27253675056, 27788448816, 5141522496, 34919962416, 9721702416, 30910208016,
   18076559376, 26649712656, 9503528976, 30692034576, 27186575376, 27721349136]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block009_count : totals block009 = 99 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
