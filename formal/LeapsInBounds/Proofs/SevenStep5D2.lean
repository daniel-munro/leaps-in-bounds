import LeapsInBounds.Proofs.SevenBase
import LeapsInBounds.Proofs.SevenLift

namespace LeapsInBounds.Proofs.Seven
set_option maxHeartbeats 500000000
set_option maxRecDepth 140000

theorem step5_2 : Allows pool5 pool2 2 2 2 :=
  allows_ok [[[0,1,2,3,4]]] (by decide +kernel)

end LeapsInBounds.Proofs.Seven
