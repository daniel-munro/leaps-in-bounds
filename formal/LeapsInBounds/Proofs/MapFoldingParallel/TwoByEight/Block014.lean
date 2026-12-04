module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block014 : List ℕ :=
  [4614246601120, 9012006785440, 11211030036880, 3595534045600, 4626326196640, 5721542857120, 7920549269920, 5661648196000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block014_count : totals block014 = 220 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
