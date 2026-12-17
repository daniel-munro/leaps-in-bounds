import LeapsInBounds.Proofs.A21L45.Result
import LeapsInBounds.Proofs.A21L45.Finish20
import LeapsInBounds.Proofs.A21L45.Finish21
import LeapsInBounds.Proofs.A21L45.Finish30
import LeapsInBounds.Proofs.A21L45.Finish31

namespace LeapsInBounds.Proofs.A21L45
open _root_.A21L45.Energy

/-- Every binary length-21 code with minimum distance at least 10 has at most 45 words. -/
theorem upper45 : LeapsInBounds.BinaryCode.UpperBound 21 10 45 :=
  _root_.A21L45.upper45_of_four C20.excluded C21.excluded C30.excluded C31.excluded

end LeapsInBounds.Proofs.A21L45
