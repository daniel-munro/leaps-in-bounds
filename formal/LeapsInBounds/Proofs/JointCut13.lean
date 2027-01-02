import LeapsInBounds.Proofs.JointNumbers

namespace LeapsInBounds.Proofs.JointDegree
open LeapsInBounds.Proofs.RamseyCounting
set_option maxRecDepth 1000000
set_option maxHeartbeats 45000000

theorem check_3_13 : check p3_12 p3_13 138 12 = true := by
  decide +kernel

end LeapsInBounds.Proofs.JointDegree
