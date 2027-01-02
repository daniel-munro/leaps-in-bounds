import LeapsInBounds.Proofs.JointInitial
import LeapsInBounds.Proofs.JointCut10
import LeapsInBounds.Proofs.JointCut11
import LeapsInBounds.Proofs.JointCut12
import LeapsInBounds.Proofs.JointCut13
import LeapsInBounds.Proofs.JointCut14
import LeapsInBounds.Proofs.JointCut15
import LeapsInBounds.Proofs.JointCut16

namespace LeapsInBounds.Proofs.JointDegree
open LeapsInBounds.Proofs.RamseyCounting LeapsInBounds.Proofs.RamseyPoints
set_option maxRecDepth 1000000
set_option maxHeartbeats 45000000

theorem sound3_10 : Sound 3 10 p3_10 :=
  row (k := 9) (p := p3_10) (Or.inr rfl) bound3_9
    (limitThree (r := 43) bound2_10) (by decide) sound3_9 check_3_10

theorem bound3_10 : Bound ![3,3,10] 329 :=
  finish (limitThree (r := 43) bound2_10) (sound3_10 329) (by decide +kernel)

theorem sound3_11 : Sound 3 11 p3_11 :=
  row (k := 10) (p := p3_11) (Or.inr rfl) bound3_10
    (limitThree (r := 51) bound2_11) (by decide) sound3_10 check_3_11

theorem bound3_11 : Bound ![3,3,11] 419 :=
  finish (limitThree (r := 51) bound2_11) (sound3_11 419) (by decide +kernel)

theorem sound3_12 : Sound 3 12 p3_12 :=
  row (k := 11) (p := p3_12) (Or.inr rfl) bound3_11
    (limitThree (r := 60) bound2_12) (by decide) sound3_11 check_3_12

theorem bound3_12 : Bound ![3,3,12] 525 :=
  finish (limitThree (r := 60) bound2_12) (sound3_12 525) (by decide +kernel)

theorem sound3_13 : Sound 3 13 p3_13 :=
  row (k := 12) (p := p3_13) (Or.inr rfl) bound3_12
    (limitThree (r := 69) bound2_13) (by decide) sound3_12 check_3_13

theorem bound3_13 : Bound ![3,3,13] 643 :=
  finish (limitThree (r := 69) bound2_13) (sound3_13 643) (by decide +kernel)

theorem sound3_14 : Sound 3 14 p3_14 :=
  row (k := 13) (p := p3_14) (Or.inr rfl) bound3_13
    (limitThree (r := 78) bound2_14) (by decide) sound3_13 check_3_14

theorem bound3_14 : Bound ![3,3,14] 772 :=
  finish (limitThree (r := 78) bound2_14) (sound3_14 772) (by decide +kernel)

theorem sound3_15 : Sound 3 15 p3_15 :=
  row (k := 14) (p := p3_15) (Or.inr rfl) bound3_14
    (limitThree (r := 88) bound2_15) (by decide) sound3_14 check_3_15

theorem bound3_15 : Bound ![3,3,15] 918 :=
  finish (limitThree (r := 88) bound2_15) (sound3_15 918) (by decide +kernel)

theorem sound3_16 : Sound 3 16 p3_16 :=
  row (k := 15) (p := p3_16) (Or.inr rfl) bound3_15
    (limitThree (r := 99) bound2_16) (by decide) sound3_15 check_3_16

theorem bound3_16 : Bound ![3,3,16] 1083 :=
  finish (limitThree (r := 99) bound2_16) (sound3_16 1083) (by decide +kernel)

theorem upper_33_7 : ThreeColorRamsey.UpperBound 3 3 7 131 := toUpper3 bound3_7

theorem upper_33_8 : ThreeColorRamsey.UpperBound 3 3 8 186 := toUpper3 bound3_8

theorem upper_33_9 : ThreeColorRamsey.UpperBound 3 3 9 252 := toUpper3 bound3_9

theorem upper_33_10 : ThreeColorRamsey.UpperBound 3 3 10 329 := toUpper3 bound3_10

theorem upper_33_11 : ThreeColorRamsey.UpperBound 3 3 11 419 := toUpper3 bound3_11

theorem upper_33_12 : ThreeColorRamsey.UpperBound 3 3 12 525 := toUpper3 bound3_12

theorem upper_33_13 : ThreeColorRamsey.UpperBound 3 3 13 643 := toUpper3 bound3_13

theorem upper_33_14 : ThreeColorRamsey.UpperBound 3 3 14 772 := toUpper3 bound3_14

theorem upper_33_15 : ThreeColorRamsey.UpperBound 3 3 15 918 := toUpper3 bound3_15

theorem upper_33_16 : ThreeColorRamsey.UpperBound 3 3 16 1083 := toUpper3 bound3_16

end LeapsInBounds.Proofs.JointDegree
