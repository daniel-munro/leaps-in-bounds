module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block090 : List ℕ :=
  [9523102447120, 1317067462720, 8940616521520, 10040128145200, 11139371337520, 2489593534480, 7914119338000, 4628484102160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block090_count : totals block090 = 176 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
