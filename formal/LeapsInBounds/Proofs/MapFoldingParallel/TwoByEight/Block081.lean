module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block081 : List ℕ :=
  [8285700113680, 9316492264720, 10411708925200, 7877931062800, 10076937475600, 11172154136080, 7323593950480, 9522600363280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block081_count : totals block081 = 209 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
