module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block102 : List ℕ :=
  [7178024538640, 1689339454240, 3888362709520, 9316915106320, 11511643329040, 3480627016720, 4923434033680, 6022677226000,
   7122188849680, 1826778276640, 4025801531920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block102_count : totals block102 = 179 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
