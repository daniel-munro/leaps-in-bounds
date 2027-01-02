import LeapsInBounds.Proofs.GridProof10
import LeapsInBounds.Proofs.GridTest11

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper8_13 : Ramsey.UpperBound 8 13 21289 := from_pass ok40 step41
theorem ok41 : Good chain41 := include_upper ok40 upper8_13
theorem upper9_12 : Ramsey.UpperBound 9 12 29669 := from_pass ok41 step42
theorem ok42 : Good chain42 := include_upper ok41 upper9_12
theorem upper10_11 : Ramsey.UpperBound 10 11 34270 := from_pass ok42 step43
theorem ok43 : Good chain43 := include_upper ok42 upper10_11
theorem upper7_15 : Ramsey.UpperBound 7 15 17912 := from_pass ok43 step44
theorem ok44 : Good chain44 := include_upper ok43 upper7_15

end LeapsInBounds.Proofs.FlagGrid
