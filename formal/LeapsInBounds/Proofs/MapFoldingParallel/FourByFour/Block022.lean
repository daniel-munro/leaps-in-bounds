module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block022 : List ℕ :=
  [1688769021280, 9316344673360, 11511072896080, 2723840345440, 3823083537760, 4922595161440, 7121618416720, 1826207843680,
   11648511718480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block022_count : totals block022 = 176 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
