module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block008 : List ℕ :=
  [8255842633120, 5786001565600, 6885513189280, 8122463765920, 6958527625120, 8131053696160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block008_count : totals block008 = 134 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
