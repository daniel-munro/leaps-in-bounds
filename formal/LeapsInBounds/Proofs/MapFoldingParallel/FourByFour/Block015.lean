module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block015 : List ℕ :=
  [5575800276640, 6120974791840, 4548766226080, 5648277849760, 5721292285600, 6893818356640, 2298723452320, 3397966644640,
   4497478268320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block015_count : totals block015 = 169 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
