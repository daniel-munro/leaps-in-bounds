module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block042 : List ℕ :=
  [4768262549920, 2299226776480, 3742033793440, 4841276985760, 5940788609440, 2844401291680, 10467681911200, 3879472615840]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block042_count : totals block042 = 192 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
