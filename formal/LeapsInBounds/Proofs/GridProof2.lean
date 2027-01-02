import LeapsInBounds.Proofs.GridProof1
import LeapsInBounds.Proofs.GridTest2

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper5_9 : Ramsey.UpperBound 5 9 305 := from_pass ok4 step5
theorem ok5 : Good chain5 := include_upper ok4 upper5_9
theorem upper6_8 : Ramsey.UpperBound 6 8 441 := from_pass ok5 step6
theorem ok6 : Good chain6 := include_upper ok5 upper6_8
theorem upper4_11 : Ramsey.UpperBound 4 11 200 := from_pass ok6 step7
theorem ok7 : Good chain7 := include_upper ok6 upper4_11
theorem upper5_10 : Ramsey.UpperBound 5 10 430 := from_pass ok7 step8
theorem ok8 : Good chain8 := include_upper ok7 upper5_10

end LeapsInBounds.Proofs.FlagGrid
