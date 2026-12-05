module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block044 : List ℕ :=
  [374356527120, 576218941200, 644921640720, 307498202640, 444936107280, 509360616720,
   578063316240, 646514357520, 82719447120, 151422146640, 215846656080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block044_count : totals block044 = 215 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
