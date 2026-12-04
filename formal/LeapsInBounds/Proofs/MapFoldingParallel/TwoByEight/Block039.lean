module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block039 : List ℕ :=
  [7101805633840, 8132597784880, 10331351556400, 7113885229360, 8144677380400, 9239894040880, 2489092559200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block039_count : totals block039 = 217 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
