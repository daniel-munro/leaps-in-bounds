module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block079 : List ℕ :=
  [11649367352080, 2282078120320, 4476806343040, 5576049535360, 1590302058880, 3785030281600, 4884273473920, 8114071054720,
   10313094310000, 11412605933680, 4614245165440, 5713488357760, 5919344798080, 5785965930880]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block079_count : totals block079 = 183 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
