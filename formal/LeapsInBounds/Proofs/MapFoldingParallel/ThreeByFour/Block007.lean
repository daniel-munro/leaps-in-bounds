module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block007 : List ℕ :=
  [17487509616, 5943670896, 14516824176, 27132176496, 35722110816, 18024372336,
   18559146096, 14296684656, 10036189296, 22651541616, 27231721536, 27248498496,
   10606614096, 31811900736]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block007_count : totals block007 = 107 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
