module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block060 : List ℕ :=
  [11648544040720, 2763616786960, 3858833447440, 6057839860240, 8256593631760, 9287385782800, 3798938786320, 4894155446800,
   10352251336720]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block060_count : totals block060 = 231 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
