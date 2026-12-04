module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block076 : List ℕ :=
  [9042102987280, 10137319647760, 5942493325840, 6973285476880, 8068502137360, 6144071576080, 7239288236560]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block076_count : totals block076 = 219 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
