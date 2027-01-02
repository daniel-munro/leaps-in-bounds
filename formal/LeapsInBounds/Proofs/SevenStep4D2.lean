import LeapsInBounds.Proofs.SevenBase
import LeapsInBounds.Proofs.SevenLift

namespace LeapsInBounds.Proofs.Seven
set_option maxHeartbeats 500000000
set_option maxRecDepth 140000

theorem step4_2 : Allows pool4 pool1 2 2 1 :=
  allows_ok [[[0,3,1,2],[0,1,2,3]]] (by decide +kernel)

end LeapsInBounds.Proofs.Seven
