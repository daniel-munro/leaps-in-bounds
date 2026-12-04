module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block074 : List ℕ :=
  [4614281389840, 5713524582160, 6813036205840, 8255843222800, 5786002155280, 6885513778960, 8122464355600, 6958528214800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block074_count : totals block074 = 178 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
