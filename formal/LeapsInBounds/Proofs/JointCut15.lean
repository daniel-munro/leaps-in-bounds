import LeapsInBounds.Proofs.JointNumbers

namespace LeapsInBounds.Proofs.JointDegree
open LeapsInBounds.Proofs.RamseyCounting
set_option maxRecDepth 1000000
set_option maxHeartbeats 45000000

theorem check_3_15 : check p3_14 p3_15 176 14 = true := by
  decide +kernel

end LeapsInBounds.Proofs.JointDegree
