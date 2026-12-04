module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block099 : List ℕ :=
  [7114934866960, 4645093799440, 6087900816400, 7187412440080, 8286655632400, 2450367542800, 5680165123600, 6225339638800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block099_count : totals block099 = 199 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
