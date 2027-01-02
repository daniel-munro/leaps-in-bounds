import LeapsInBounds.Proofs.JointNumbers

namespace LeapsInBounds.Proofs.JointDegree
open LeapsInBounds.Proofs.RamseyCounting
set_option maxRecDepth 1000000
set_option maxHeartbeats 45000000

theorem check_3_4 : check p3_3 p3_4 16 3 = true := by
  decide +kernel

theorem check_3_5 : check p3_4 p3_5 26 4 = true := by
  decide +kernel

theorem check_3_6 : check p3_5 p3_6 34 5 = true := by
  decide +kernel

theorem check_3_7 : check p3_6 p3_7 46 6 = true := by
  decide +kernel

theorem check_3_8 : check p3_7 p3_8 58 7 = true := by
  decide +kernel

theorem check_3_9 : check p3_8 p3_9 72 8 = true := by
  decide +kernel

end LeapsInBounds.Proofs.JointDegree
