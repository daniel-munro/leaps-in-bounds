module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block084 : List ℕ :=
  [9459214677040, 1252424714080, 11074728588880, 5779318015840, 7978341271120, 9077852894800, 10177096087120, 1389863536480,
   3584591759200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block084_count : totals block084 = 162 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
