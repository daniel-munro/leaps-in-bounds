import LeapsInBounds.Proofs.GridProof12
import LeapsInBounds.Proofs.GridTest13

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper9_14 : Ramsey.UpperBound 9 14 77662 := from_pass ok48 step49
theorem ok49 : Good chain49 := include_upper ok48 upper9_14
theorem upper10_13 : Ramsey.UpperBound 10 13 105777 := from_pass ok49 step50
theorem ok50 : Good chain50 := include_upper ok49 upper10_13
theorem upper9_15 : Ramsey.UpperBound 9 15 121160 := from_pass ok50 step51
theorem ok51 : Good chain51 := include_upper ok50 upper9_15
theorem upper10_14 : Ramsey.UpperBound 10 14 176022 := from_pass ok51 step52
theorem ok52 : Good chain52 := include_upper ok51 upper10_14

end LeapsInBounds.Proofs.FlagGrid
