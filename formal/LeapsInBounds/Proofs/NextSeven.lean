import LeapsInBounds.Proofs.NextIf
import LeapsInBounds.Proofs.SevenUpper

namespace LeapsInBounds.Proofs.JointDegree
theorem next_seven : ThreeColorRamsey.UpperBound 3 3 7 130 :=
  next_if Seven.upper_3_7

#print axioms next_seven
end LeapsInBounds.Proofs.JointDegree
