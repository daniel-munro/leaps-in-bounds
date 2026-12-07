module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block089 : List ℕ :=
  [10601424455440, 8131583387920, 7869826378000, 7178050316560, 8350576387600, 7878416308240, 8423590823440]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block089_count : totals block089 = 156 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
