import LeapsInBounds.Proofs.GridProof5
import LeapsInBounds.Proofs.GridTest6

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper4_14 : Ramsey.UpperBound 4 14 388 := from_pass ok20 step21
theorem ok21 : Good chain21 := include_upper ok20 upper4_14
theorem upper5_13 : Ramsey.UpperBound 5 13 1103 := from_pass ok21 step22
theorem ok22 : Good chain22 := include_upper ok21 upper5_13
theorem upper6_12 : Ramsey.UpperBound 6 12 2317 := from_pass ok22 step23
theorem ok23 : Good chain23 := include_upper ok22 upper6_12
theorem upper7_11 : Ramsey.UpperBound 7 11 3681 := from_pass ok23 step24
theorem ok24 : Good chain24 := include_upper ok23 upper7_11

end LeapsInBounds.Proofs.FlagGrid
