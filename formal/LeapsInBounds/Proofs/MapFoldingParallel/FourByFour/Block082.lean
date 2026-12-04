module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block082 : List ℕ :=
  [10112622241360, 11212133865040, 5723448780640, 7922472035920, 6895974852400, 8068500923440]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block082_count : totals block082 = 185 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
