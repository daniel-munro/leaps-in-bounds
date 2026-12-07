module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block001 : List ℕ :=
  [1251251558560, 2282043709600, 3377260370080, 7775020554400, 1452829808800, 2548046469280, 7976598804640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block001_count : totals block001 = 237 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
