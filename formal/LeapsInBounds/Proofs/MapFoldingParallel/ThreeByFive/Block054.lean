module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block054 : List ℕ :=
  [79328351280, 143752860720, 418629653280, 487080694560, 555783394080, 87918285600,
   427219587600, 495670628880, 564373328400, 100533637920, 375410430480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block054_count : totals block054 = 278 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
