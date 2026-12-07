module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block036 : List ℕ :=
  [2861864936320, 10489440588400, 2282650625440, 4477378848160, 5022553363360, 6122064987040, 7221308179360, 10451105760160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block036_count : totals block036 = 144 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
