module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block040 : List ℕ :=
  [3584309219680, 4615101370720, 6814124622160, 9012878393680, 11211884806480, 6006667616560, 7101884277040]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block040_count : totals block040 = 225 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
