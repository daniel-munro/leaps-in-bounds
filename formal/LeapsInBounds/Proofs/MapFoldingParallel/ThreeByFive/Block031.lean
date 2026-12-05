module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block031 : List ℕ :=
  [225035360640, 289459870080, 358162569600, 426613610880, 564052498800, 353918785920,
   422369827200, 491072526720, 302109628800, 370560670080, 434985179520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block031_count : totals block031 = 213 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
