module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block014 : List ℕ :=
  [228244091280, 296946790800, 361371300240, 156822364560, 225525064080, 289949573520,
   82247709840, 150698751120, 215123260560, 352561165200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block014_count : totals block014 = 207 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
