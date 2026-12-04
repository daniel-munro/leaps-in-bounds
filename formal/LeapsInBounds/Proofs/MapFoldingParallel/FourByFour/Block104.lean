module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block104 : List ℕ :=
  [8256380093200, 5787344331280, 6886855954960, 7986099147280, 6959870390800, 8059113583120, 8264970023440, 8131591156240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block104_count : totals block104 = 177 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
