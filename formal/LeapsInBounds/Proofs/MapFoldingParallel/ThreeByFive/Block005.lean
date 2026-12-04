module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block005 : List ℕ :=
  [499662330000, 228847654800, 297298696080, 361723205520, 499161110160, 567863809680,
   229382428560, 499695883920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block005_count : totals block005 = 225 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
