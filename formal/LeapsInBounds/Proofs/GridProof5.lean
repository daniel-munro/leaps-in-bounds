import LeapsInBounds.Proofs.GridProof4
import LeapsInBounds.Proofs.GridTest5

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper5_12 : Ramsey.UpperBound 5 12 835 := from_pass ok16 step17
theorem ok17 : Good chain17 := include_upper ok16 upper5_12
theorem upper6_11 : Ramsey.UpperBound 6 11 1566 := from_pass ok17 step18
theorem ok18 : Good chain18 := include_upper ok17 upper6_11
theorem upper7_10 : Ramsey.UpperBound 7 10 2377 := from_pass ok18 step19
theorem ok19 : Good chain19 := include_upper ok18 upper7_10
theorem upper8_9 : Ramsey.UpperBound 8 9 2948 := from_pass ok19 step20
theorem ok20 : Good chain20 := include_upper ok19 upper8_9

end LeapsInBounds.Proofs.FlagGrid
