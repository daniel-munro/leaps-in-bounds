import LeapsInBounds.Proofs.SevenFinish
import LeapsInBounds.Proofs.SevenOccur

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/-- Every graph on 23 vertices has a triangle or a stable set of size seven. -/
theorem upper_3_7 : LeapsInBounds.Ramsey.UpperBound 3 7 23 :=
  upper_of_check pairs12

theorem graver_yackel_conclusion : GY.R37.LemmasGY :=
  lemmas_of_upper upper_3_7

#print axioms upper_3_7
#print axioms graver_yackel_conclusion

end LeapsInBounds.Proofs.Seven
