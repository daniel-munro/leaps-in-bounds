import LeapsInBounds.Proofs.GridProof3
import LeapsInBounds.Proofs.GridTest4

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper6_10 : Ramsey.UpperBound 6 10 1074 := from_pass ok12 step13
theorem ok13 : Good chain13 := include_upper ok12 upper6_10
theorem upper7_9 : Ramsey.UpperBound 7 9 1501 := from_pass ok13 step14
theorem ok14 : Good chain14 := include_upper ok13 upper7_9
theorem upper8_8 : Ramsey.UpperBound 8 8 1673 := from_pass ok14 step15
theorem ok15 : Good chain15 := include_upper ok14 upper8_8
theorem upper4_13 : Ramsey.UpperBound 4 13 320 := from_pass ok15 step16
theorem ok16 : Good chain16 := include_upper ok15 upper4_13

end LeapsInBounds.Proofs.FlagGrid
