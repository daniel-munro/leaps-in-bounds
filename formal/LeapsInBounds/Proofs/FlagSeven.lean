import LeapsInBounds.Proofs.FlagCase5
import LeapsInBounds.Proofs.FlagCase6
import LeapsInBounds.Proofs.FlagCase7
import LeapsInBounds.Proofs.SevenUpper

namespace LeapsInBounds.Proofs.FlagSeven
open LeapsInBounds.Proofs.RamseyPoints LeapsInBounds.Proofs.RamseyCounting
set_option maxHeartbeats 500000000
set_option maxRecDepth 256000

theorem init_ok : Good initial :=
  include_upper (show Good (sixTable.take 20) from sixTo20) Seven.upper_3_7

theorem upper_5_7 : Ramsey.UpperBound 5 7 139 := from_pass init_ok proof5

theorem middle_ok : Good middle := include_upper init_ok upper_5_7

theorem upper_6_7 : Ramsey.UpperBound 6 7 264 := from_pass middle_ok proof6

theorem finish_ok : Good finish := include_upper middle_ok upper_6_7

theorem upper_7_7 : Ramsey.UpperBound 7 7 475 := from_pass finish_ok proof7

#print axioms upper_5_7
#print axioms upper_6_7
#print axioms upper_7_7
end LeapsInBounds.Proofs.FlagSeven
