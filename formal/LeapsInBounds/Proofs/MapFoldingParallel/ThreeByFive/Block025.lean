module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block025 : List ℕ :=
  [515956380480, 580380889920, 87283962720, 155986662240, 563739005520, 156020216160,
   224722915680, 289147425120, 357598466400, 495037354320, 229319872800, 298022572320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block025_count : totals block025 = 245 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
