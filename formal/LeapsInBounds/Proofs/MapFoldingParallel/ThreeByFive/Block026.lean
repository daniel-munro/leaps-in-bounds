module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block026 : List ℕ :=
  [362447081760, 430898123040, 241935225120, 310637924640, 379088965920, 168955253040,
   306394140960, 374845182240, 443547881760, 507972391200, 95973315120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block026_count : totals block026 = 218 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
