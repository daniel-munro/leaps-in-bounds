module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block040 : List ℕ :=
  [176923437120, 245374478400, 382813366320, 151741954320, 216166463760, 284869163280,
   353320204560, 172930459920, 241633159440, 310084200720, 91377334560, 228816222480,
   297267263760, 361691773200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block040_count : totals block040 = 246 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
