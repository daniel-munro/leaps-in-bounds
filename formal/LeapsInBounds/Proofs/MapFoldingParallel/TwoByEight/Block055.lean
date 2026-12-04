module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block055 : List ℕ :=
  [6006664940080, 7101881600560, 8132673751600, 2716184173120, 7113961196080, 8144753347120, 9239970007600, 1552499759680,
   9180075346480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block055_count : totals block055 = 232 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
