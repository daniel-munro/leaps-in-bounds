import LeapsInBounds.Proofs.JointNumbers

namespace LeapsInBounds.Proofs.JointDegree
open LeapsInBounds.Proofs.RamseyCounting
set_option maxRecDepth 1000000
set_option maxHeartbeats 45000000

theorem check_3_11 : check p3_10 p3_11 102 10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.JointDegree
