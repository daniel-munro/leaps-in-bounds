module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block069 : List ℕ :=
  [1397853076000, 3596876327440, 4627668478480, 5722885138960, 10120645323280, 1599431326240, 3798454577680, 4893671238160,
   10322223573520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block069_count : totals block069 = 240 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
