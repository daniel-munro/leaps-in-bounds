module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block054 : List ℕ :=
  [11412857588080, 4614496819840, 4820353260160, 5919596452480, 3660963748480, 3733441321600, 4832684513920, 2642534308480,
   6971575081600, 8144101153360, 9316627212880]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block054_count : totals block054 = 182 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
