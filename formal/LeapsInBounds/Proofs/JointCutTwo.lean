import LeapsInBounds.Proofs.JointNumbers

namespace LeapsInBounds.Proofs.JointDegree
open LeapsInBounds.Proofs.RamseyCounting
set_option maxRecDepth 1000000
set_option maxHeartbeats 45000000

theorem check_2_4 : check p2_3 p2_4 3 0 = true := by
  decide +kernel

theorem check_2_5 : check p2_4 p2_5 4 0 = true := by
  decide +kernel

theorem check_2_6 : check p2_5 p2_6 5 0 = true := by
  decide +kernel

theorem check_2_7 : check p2_6 p2_7 6 0 = true := by
  decide +kernel

theorem check_2_8 : check p2_7 p2_8 7 0 = true := by
  decide +kernel

theorem check_2_9 : check p2_8 p2_9 8 0 = true := by
  decide +kernel

theorem check_2_10 : check p2_9 p2_10 9 0 = true := by
  decide +kernel

theorem check_2_11 : check p2_10 p2_11 10 0 = true := by
  decide +kernel

theorem check_2_12 : check p2_11 p2_12 11 0 = true := by
  decide +kernel

theorem check_2_13 : check p2_12 p2_13 12 0 = true := by
  decide +kernel

theorem check_2_14 : check p2_13 p2_14 13 0 = true := by
  decide +kernel

theorem check_2_15 : check p2_14 p2_15 14 0 = true := by
  decide +kernel

theorem check_2_16 : check p2_15 p2_16 15 0 = true := by
  decide +kernel

end LeapsInBounds.Proofs.JointDegree
