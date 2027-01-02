import LeapsInBounds.Proofs.GridSeed
import LeapsInBounds.Proofs.GridTest1

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper4_8 : Ramsey.UpperBound 4 8 90 := from_pass ok0 step1
theorem ok1 : Good chain1 := include_upper ok0 upper4_8
theorem upper4_9 : Ramsey.UpperBound 4 9 120 := from_pass ok1 step2
theorem ok2 : Good chain2 := include_upper ok1 upper4_9
theorem upper5_8 : Ramsey.UpperBound 5 8 210 := from_pass ok2 step3
theorem ok3 : Good chain3 := include_upper ok2 upper5_8
theorem upper4_10 : Ramsey.UpperBound 4 10 157 := from_pass ok3 step4
theorem ok4 : Good chain4 := include_upper ok3 upper4_10

end LeapsInBounds.Proofs.FlagGrid
