module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block033 : List ℕ :=
  [560379205200, 629081904720, 173832148560, 448708941120, 517159982400, 581584491840,
   650287191360, 78191679600, 142616189040]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block033_count : totals block033 = 235 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
