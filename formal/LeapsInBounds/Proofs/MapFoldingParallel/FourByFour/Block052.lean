module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block052 : List ℕ :=
  [10039358800720, 3648733725280, 4748245348960, 3584309219680, 4756835279200, 5929361350960, 10258402124080, 8068251918640,
   9167495110960, 9239972684080, 6981339980080, 8080583172400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block052_count : totals block052 = 181 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
