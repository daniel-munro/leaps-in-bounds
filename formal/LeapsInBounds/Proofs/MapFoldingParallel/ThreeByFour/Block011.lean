module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block011 : List ℕ :=
  [18108024336, 18642798096, 23206200336, 9534993936, 22150346256, 23743063056,
   32316216336, 13445334336, 22035268656, 18025514256, 22588916496, 23123690256]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block011_count : totals block011 = 111 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
