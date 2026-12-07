module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block042 : List ℕ :=
  [10275294683440, 8350864122160, 9446080782640, 10476872933680, 1453754762080, 2548971422560, 9179593384240, 10274810044720,
   2587339796800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block042_count : totals block042 = 200 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
