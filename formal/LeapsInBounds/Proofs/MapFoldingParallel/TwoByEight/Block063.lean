module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block063 : List ℕ :=
  [8286121388560, 9316913539600, 10412130200080, 4833854790160, 5929071450640, 6959863601680, 3742397274640, 5941151046160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block063_count : totals block063 = 216 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
