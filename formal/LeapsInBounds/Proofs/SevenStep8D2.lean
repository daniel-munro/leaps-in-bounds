import LeapsInBounds.Proofs.SevenBase
import LeapsInBounds.Proofs.SevenLift

namespace LeapsInBounds.Proofs.Seven
set_option maxHeartbeats 500000000
set_option maxRecDepth 140000

theorem step8_2 : Allows pool8 pool5 3 2 2 :=
  allows_ok [[[0,1,2,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,1,2,3,6,7,4,5],[0,1,2,3,4,5,6,7],[0,1,2,5,7,3,6,4],[0,1,2,5,6,4,7,3],[0,1,2,4,7,6,3,5],[0,1,2,5,7,3,6,4],[0,1,2,6,5,4,3,7],[0,1,2,7,5,3,4,6]]] (by decide +kernel)

end LeapsInBounds.Proofs.Seven
