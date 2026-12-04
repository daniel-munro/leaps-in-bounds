module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block043 : List ℕ :=
  [517884491280, 582309000720, 650760042000, 443058178320, 507482687760, 576185387280,
   371636451600, 436060961040, 504763660560, 573214701840]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block043_count : totals block043 = 202 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
