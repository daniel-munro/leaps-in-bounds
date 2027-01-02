import LeapsInBounds.Proofs.GridProof9
import LeapsInBounds.Proofs.GridTest10

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper9_11 : Ramsey.UpperBound 9 11 17434 := from_pass ok36 step37
theorem ok37 : Good chain37 := include_upper ok36 upper9_11
theorem upper10_10 : Ramsey.UpperBound 10 10 19056 := from_pass ok37 step38
theorem ok38 : Good chain38 := include_upper ok37 upper10_10
theorem upper6_15 : Ramsey.UpperBound 6 15 6127 := from_pass ok38 step39
theorem ok39 : Good chain39 := include_upper ok38 upper6_15
theorem upper7_14 : Ramsey.UpperBound 7 14 12566 := from_pass ok39 step40
theorem ok40 : Good chain40 := include_upper ok39 upper7_14

end LeapsInBounds.Proofs.FlagGrid
