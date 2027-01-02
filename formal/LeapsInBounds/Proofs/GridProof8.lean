import LeapsInBounds.Proofs.GridProof7
import LeapsInBounds.Proofs.GridTest8

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper6_13 : Ramsey.UpperBound 6 13 3262 := from_pass ok28 step29
theorem ok29 : Good chain29 := include_upper ok28 upper6_13
theorem upper7_12 : Ramsey.UpperBound 7 12 5807 := from_pass ok29 step30
theorem ok30 : Good chain30 := include_upper ok29 upper7_12
theorem upper8_11 : Ramsey.UpperBound 8 11 8327 := from_pass ok30 step31
theorem ok31 : Good chain31 := include_upper ok30 upper8_11
theorem upper9_10 : Ramsey.UpperBound 9 10 9986 := from_pass ok31 step32
theorem ok32 : Good chain32 := include_upper ok31 upper9_10

end LeapsInBounds.Proofs.FlagGrid
