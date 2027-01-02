import LeapsInBounds.Proofs.FlagSeven
import LeapsInBounds.Proofs.FlagInputs
import LeapsInBounds.Proofs.GridZero

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper3_8 : Ramsey.UpperBound 3 8 30 := FlagInputs.from_two FlagInputs.bound2_8
theorem upper3_9 : Ramsey.UpperBound 3 9 37 := FlagInputs.from_two FlagInputs.bound2_9
theorem upper3_10 : Ramsey.UpperBound 3 10 44 := FlagInputs.from_two FlagInputs.bound2_10
theorem upper3_11 : Ramsey.UpperBound 3 11 52 := FlagInputs.from_two FlagInputs.bound2_11
theorem upper3_12 : Ramsey.UpperBound 3 12 61 := FlagInputs.from_two FlagInputs.bound2_12
theorem upper3_13 : Ramsey.UpperBound 3 13 70 := FlagInputs.from_two FlagInputs.bound2_13
theorem upper3_14 : Ramsey.UpperBound 3 14 79 := FlagInputs.from_two FlagInputs.bound2_14
theorem upper3_15 : Ramsey.UpperBound 3 15 89 := FlagInputs.from_two FlagInputs.bound2_15

theorem ok0 : Good chain0 :=
  (include_upper (include_upper (include_upper (include_upper (include_upper (include_upper (include_upper (include_upper (include_upper finish_ok FlagSeven.upper_7_7) upper3_8) upper3_9) upper3_10) upper3_11) upper3_12) upper3_13) upper3_14) upper3_15)

end LeapsInBounds.Proofs.FlagGrid
