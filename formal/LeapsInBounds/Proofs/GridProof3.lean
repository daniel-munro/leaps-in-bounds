import LeapsInBounds.Proofs.GridProof2
import LeapsInBounds.Proofs.GridTest3

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper6_9 : Ramsey.UpperBound 6 9 693 := from_pass ok8 step9
theorem ok9 : Good chain9 := include_upper ok8 upper6_9
theorem upper7_8 : Ramsey.UpperBound 7 8 872 := from_pass ok9 step10
theorem ok10 : Good chain10 := include_upper ok9 upper7_8
theorem upper4_12 : Ramsey.UpperBound 4 12 260 := from_pass ok10 step11
theorem ok11 : Good chain11 := include_upper ok10 upper4_12
theorem upper5_11 : Ramsey.UpperBound 5 11 609 := from_pass ok11 step12
theorem ok12 : Good chain12 := include_upper ok11 upper5_11

end LeapsInBounds.Proofs.FlagGrid
