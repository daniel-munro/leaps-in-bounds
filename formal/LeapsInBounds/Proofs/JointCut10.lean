import LeapsInBounds.Proofs.JointNumbers

namespace LeapsInBounds.Proofs.JointDegree
open LeapsInBounds.Proofs.RamseyCounting
set_option maxRecDepth 1000000
set_option maxHeartbeats 45000000

theorem check_3_10 : check p3_9 p3_10 86 9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.JointDegree
