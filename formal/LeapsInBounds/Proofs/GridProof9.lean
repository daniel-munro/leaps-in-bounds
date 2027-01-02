import LeapsInBounds.Proofs.GridProof8
import LeapsInBounds.Proofs.GridTest9

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper5_15 : Ramsey.UpperBound 5 15 1851 := from_pass ok32 step33
theorem ok33 : Good chain33 := include_upper ok32 upper5_15
theorem upper6_14 : Ramsey.UpperBound 6 14 4534 := from_pass ok33 step34
theorem ok34 : Good chain34 := include_upper ok33 upper6_14
theorem upper7_13 : Ramsey.UpperBound 7 13 8741 := from_pass ok34 step35
theorem ok35 : Good chain35 := include_upper ok34 upper7_13
theorem upper8_12 : Ramsey.UpperBound 8 12 13682 := from_pass ok35 step36
theorem ok36 : Good chain36 := include_upper ok35 upper8_12

end LeapsInBounds.Proofs.FlagGrid
