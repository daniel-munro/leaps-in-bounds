import LeapsInBounds.Proofs.SevenBase
import LeapsInBounds.Proofs.SevenLift

namespace LeapsInBounds.Proofs.Seven
set_option maxHeartbeats 500000000
set_option maxRecDepth 140000

theorem step8_3 : Allows pool8 pool4 3 3 2 :=
  allows_ok [[[0,4,5,3,7,2,6,1],[0,4,5,3,6,2,7,1],[0,6,7,3,5,2,4,1],[5,1,4,6,0,7,3,2],[0,6,7,3,4,2,5,1],[0,6,7,4,3,2,1,5],[0,6,7,5,3,1,2,4],[0,4,5,6,3,2,1,7]],[[0,4,5,2,6,7,1,3],[3,4,2,6,0,7,5,1],[0,1,2,3,4,5,6,7]],[]] (by decide +kernel)

end LeapsInBounds.Proofs.Seven
