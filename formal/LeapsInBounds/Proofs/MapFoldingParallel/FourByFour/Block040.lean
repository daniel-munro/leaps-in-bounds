module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block040 : List ℕ :=
  [8123969737120, 9223212929440, 10322724553120, 3734515257760, 5929243480480, 2643608244640, 8068134048160, 9167377240480,
   10266888864160, 2716085817760, 9239854813600, 10339366437280, 2789100253600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block040_count : totals block040 = 164 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
