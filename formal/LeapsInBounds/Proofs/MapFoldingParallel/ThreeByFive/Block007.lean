module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block007 : List ℕ :=
  [444683392080, 509107901520, 577558942800, 646261642320, 82216244880, 150667286160,
   215091795600, 283794495120, 90789398160, 159240439440]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block007_count : totals block007 = 245 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
