module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block061 : List ℕ :=
  [2489056664080, 7913582467600, 9012825659920, 10112337283600, 4627947231760, 6822675454480, 2433220975120, 7857746778640,
   8956989970960, 10056501594640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block061_count : totals block061 = 160 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
