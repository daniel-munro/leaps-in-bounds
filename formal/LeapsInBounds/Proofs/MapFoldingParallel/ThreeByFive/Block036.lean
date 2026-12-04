module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block036 : List ℕ :=
  [653681497680, 233095436400, 301546477680, 370249177200, 434673686640, 241685370720,
   310136412000, 378839111520, 168956205120, 306395093040, 374846134320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block036_count : totals block036 = 246 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
