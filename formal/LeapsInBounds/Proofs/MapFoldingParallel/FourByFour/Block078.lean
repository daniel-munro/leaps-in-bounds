module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block078 : List ℕ :=
  [1689624654880, 4988159533840, 9317200306960, 11511928529680, 3480912217360, 4580423841040, 5817374417680, 6023230858000,
   7122474050320, 1827063477280, 5125598356240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block078_count : totals block078 = 176 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
