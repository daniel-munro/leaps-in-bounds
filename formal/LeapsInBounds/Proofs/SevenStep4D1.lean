import LeapsInBounds.Proofs.SevenBase
import LeapsInBounds.Proofs.SevenLift

namespace LeapsInBounds.Proofs.Seven
set_option maxHeartbeats 500000000
set_option maxRecDepth 140000

theorem step4_1 : Allows pool4 pool2 2 1 1 :=
  allows_ok [[[0,1,2,3],[0,1,2,3],[0,1,3,2]]] (by decide +kernel)

end LeapsInBounds.Proofs.Seven
