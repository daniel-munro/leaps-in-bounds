module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block010 : List ℕ :=
  [3378336069280, 5577342482080, 1728782296480, 2823998956960, 5023005369760, 2489227507360, 3584444167840, 4615236318880,
   2764104295840]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block010_count : totals block010 = 214 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
