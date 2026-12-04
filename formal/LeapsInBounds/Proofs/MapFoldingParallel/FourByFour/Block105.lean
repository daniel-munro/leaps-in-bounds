module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block105 : List ℕ :=
  [7178058084880, 1689373000480, 3888396255760, 4987907879440, 6087151071760, 9316948652560, 11511676875280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block105_count : totals block105 = 174 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
