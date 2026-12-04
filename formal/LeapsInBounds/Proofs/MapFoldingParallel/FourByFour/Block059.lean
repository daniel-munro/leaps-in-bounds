module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block059 : List ℕ :=
  [9022268860240, 6896260053040, 7995771676720, 8068786112560, 9241312183600, 8287779112240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block059_count : totals block059 = 169 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
