module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block041 : List ℕ :=
  [430394472720, 99950487840, 237389375760, 305840417040, 374543116560, 421838215440,
   490540914960, 627978819600, 378602211600, 447304911120, 649167325200, 306645711120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block041_count : totals block041 = 241 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
