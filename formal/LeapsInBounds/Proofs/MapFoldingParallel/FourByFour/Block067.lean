module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block067 : List ℕ :=
  [10257328187920, 6971692952080, 9166421174800, 2578211879440, 3677723503120, 4776966695440, 10201492498960, 9303859997200,
   9042102987280, 8350326925840, 8977678481680]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block067_count : totals block067 = 147 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
