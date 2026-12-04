module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block083 : List ℕ :=
  [5941158814480, 6971950965520, 8067167626000, 10266174038800, 8007272964880, 9102489625360, 7178059064080, 8273275724560]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block083_count : totals block083 = 215 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
