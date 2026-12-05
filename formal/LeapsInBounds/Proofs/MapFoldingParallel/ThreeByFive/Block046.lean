module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block046 : List ℕ :=
  [224721803280, 289146312720, 357597354000, 168634456080, 237337155600, 305788196880,
   95654484000, 233093371920, 301544413200, 370247112720]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block046_count : totals block046 = 200 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
