module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block012 : List ℕ :=
  [22605693456, 23140467216, 18878005776, 6027576096, 14617510416, 27232862736,
   35806016016, 13561656336, 18125058576, 18659832336, 6564438816, 15154373136,
   36342878736]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block012_count : totals block012 = 97 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
