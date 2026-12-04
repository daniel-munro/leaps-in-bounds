module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block080 : List ℕ :=
  [4832432859520, 2642282654080, 3741525846400, 6971323427200, 8143849498960, 2788311541600, 3887554733920, 9316375570000,
   8152439429200, 2861325977440]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block080_count : totals block080 = 179 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
