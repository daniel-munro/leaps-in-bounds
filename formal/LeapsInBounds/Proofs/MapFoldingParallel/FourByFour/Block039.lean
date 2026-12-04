module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block039 : List ℕ :=
  [2861898482560, 10489474134640, 3378083435680, 3923257950880, 4550609506720, 3858833445280, 3597076435360, 2699443933600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block039_count : totals block039 = 161 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
