import LeapsInBounds.Proofs.GridProof11
import LeapsInBounds.Proofs.GridTest12

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper8_14 : Ramsey.UpperBound 8 14 32346 := from_pass ok44 step45
theorem ok45 : Good chain45 := include_upper ok44 upper8_14
theorem upper9_13 : Ramsey.UpperBound 9 13 48709 := from_pass ok45 step46
theorem ok46 : Good chain46 := include_upper ok45 upper9_13
theorem upper10_12 : Ramsey.UpperBound 10 12 61254 := from_pass ok46 step47
theorem ok47 : Good chain47 := include_upper ok46 upper10_12
theorem upper8_15 : Ramsey.UpperBound 8 15 48472 := from_pass ok47 step48
theorem ok48 : Good chain48 := include_upper ok47 upper8_15

end LeapsInBounds.Proofs.FlagGrid
