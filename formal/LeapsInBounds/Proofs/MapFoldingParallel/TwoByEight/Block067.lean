module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block067 : List ℕ :=
  [5721459096160, 7920482347600, 4767976356400, 5798768507440, 6893985167920, 2715248319040, 7113025342000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block067_count : totals block067 = 229 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
