import LeapsInBounds.Proofs.SevenBase
import LeapsInBounds.Proofs.SevenLift

namespace LeapsInBounds.Proofs.Seven
set_option maxHeartbeats 500000000
set_option maxRecDepth 140000

theorem step13_4 : Allows pool13 pool8 4 4 4 :=
  allows_ok [[[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,6,5,2,7,11,8,12,9,4,3,1,10]],[],[]] (by decide +kernel)

end LeapsInBounds.Proofs.Seven
