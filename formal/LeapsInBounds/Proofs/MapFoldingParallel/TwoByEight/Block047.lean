module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block047 : List ℕ :=
  [4548730460800, 6747736873600, 4488835799680, 5584052460160, 3659621898880, 4754838559360, 5785630710400, 9522248902480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block047_count : totals block047 = 241 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
