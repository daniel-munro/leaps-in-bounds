module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block058 : List ℕ :=
  [1252676368480, 9975737050960, 11074980243280, 5779569670240, 9078104549200, 1390115190880, 3584843413600, 10113175873360,
   11212419065680, 5723733981280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block058_count : totals block058 = 168 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
