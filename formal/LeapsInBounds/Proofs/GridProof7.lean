import LeapsInBounds.Proofs.GridProof6
import LeapsInBounds.Proofs.GridTest7

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper8_10 : Ramsey.UpperBound 8 10 4985 := from_pass ok24 step25
theorem ok25 : Good chain25 := include_upper ok24 upper8_10
theorem upper9_9 : Ramsey.UpperBound 9 9 5534 := from_pass ok25 step26
theorem ok26 : Good chain26 := include_upper ok25 upper9_9
theorem upper4_15 : Ramsey.UpperBound 4 15 466 := from_pass ok26 step27
theorem ok27 : Good chain27 := include_upper ok26 upper4_15
theorem upper5_14 : Ramsey.UpperBound 5 14 1428 := from_pass ok27 step28
theorem ok28 : Good chain28 := include_upper ok27 upper5_14

end LeapsInBounds.Proofs.FlagGrid
