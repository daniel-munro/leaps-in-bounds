module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block039 : List ℕ :=
  [444685489200, 509109998640, 577561039920, 646263739440, 78442297680, 142866807120,
   211569506640, 280020547920, 417459435840, 108220737600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block039_count : totals block039 = 233 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
