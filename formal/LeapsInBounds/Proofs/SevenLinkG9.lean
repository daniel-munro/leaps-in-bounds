import LeapsInBounds.Proofs.SevenSearch

namespace LeapsInBounds.Proofs.Seven
set_option maxHeartbeats 500000000
set_option maxRecDepth 140000

theorem LinkG9 : excludes [1316,306,23,0,74,25,0,10,3,0,1,0] = true := by decide +kernel

end LeapsInBounds.Proofs.Seven
