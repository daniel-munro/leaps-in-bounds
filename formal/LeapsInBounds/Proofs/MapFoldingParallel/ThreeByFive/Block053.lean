module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block053 : List ℕ :=
  [370499162640, 434923672080, 233880195600, 302582895120, 160898257680, 298336162320,
   362760671760, 431463371280, 499914412560]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block053_count : totals block053 = 238 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
