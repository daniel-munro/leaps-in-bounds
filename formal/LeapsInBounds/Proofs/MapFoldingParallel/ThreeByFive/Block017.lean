module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block017 : List ℕ :=
  [435740488080, 504191529360, 641630417280, 422923551120, 491374592400, 560077291920,
   379687547280, 448138588560, 516841288080, 581265797520, 350194385520, 487633273440,
   556084314720, 624787014240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block017_count : totals block017 = 243 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
