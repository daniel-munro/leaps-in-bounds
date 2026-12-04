module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block044 : List ℕ :=
  [6121511662240, 4550108402080, 5649620025760, 6748863218080, 5722634461600, 6821877653920, 5030858400160, 6130101592480,
   6894355227040, 2299260322720, 4635722523040, 5734965715360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block044_count : totals block044 = 182 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
