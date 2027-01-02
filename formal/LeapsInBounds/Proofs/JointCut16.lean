import LeapsInBounds.Proofs.JointNumbers

namespace LeapsInBounds.Proofs.JointDegree
open LeapsInBounds.Proofs.RamseyCounting
set_option maxRecDepth 1000000
set_option maxHeartbeats 45000000

theorem check_3_16 : check p3_15 p3_16 198 15 = true := by
  decide +kernel

end LeapsInBounds.Proofs.JointDegree
