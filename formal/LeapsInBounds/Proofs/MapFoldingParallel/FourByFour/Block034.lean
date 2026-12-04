module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block034 : List ℕ :=
  [4614784124320, 6057591141280, 7156834333600, 8256345957280, 5787310195360, 5993166635680, 7092409828000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block034_count : totals block034 = 185 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
