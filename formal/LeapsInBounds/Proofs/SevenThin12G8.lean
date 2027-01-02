import LeapsInBounds.Proofs.SevenBase

namespace LeapsInBounds.Proofs.Seven
set_option maxHeartbeats 500000000
set_option maxRecDepth 140000

theorem thin12_8 : scarce 4 [1316,294,57,0,74,25,0,10,3,0,1,0] = true := by decide +kernel

end LeapsInBounds.Proofs.Seven
