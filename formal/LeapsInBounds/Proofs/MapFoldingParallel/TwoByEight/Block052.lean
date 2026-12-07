module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block052 : List ℕ :=
  [3661042391680, 4756259052160, 5787051203200, 2569584876160, 4768338647680, 5799130798720, 6894347459200, 1405900462720,
   6834452798080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block052_count : totals block052 = 226 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
