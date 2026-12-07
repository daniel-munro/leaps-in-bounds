module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block001 : List ℕ :=
  [1251820734880, 6676346538400, 7775589730720, 8875101354400, 11074124609680, 5778714036640, 5984570476960, 7083813669280,
   9420275869600, 1389259557280, 3583987780000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block001_count : totals block001 = 172 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
