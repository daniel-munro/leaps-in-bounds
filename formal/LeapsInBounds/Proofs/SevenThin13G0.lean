import LeapsInBounds.Proofs.SevenBase

namespace LeapsInBounds.Proofs.Seven
set_option maxHeartbeats 500000000
set_option maxRecDepth 140000

theorem thin13_0 : scarce 3 [2376,804,142,53,0,38,33,0,10,3,0,1,0] = true := by decide +kernel

end LeapsInBounds.Proofs.Seven
