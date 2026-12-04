module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block014 : List ℕ :=
  [11356554336400, 8066624068000, 7113090996640, 8285617067680, 7259119884160, 9458143139440, 3377045460640, 4476288652960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block014_count : totals block014 = 182 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
