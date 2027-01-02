import LeapsInBounds.Proofs.JointTwo
import LeapsInBounds.Proofs.JointCutSmall

namespace LeapsInBounds.Proofs.JointDegree
open LeapsInBounds.Proofs.RamseyCounting LeapsInBounds.Proofs.RamseyPoints
set_option maxRecDepth 1000000
set_option maxHeartbeats 45000000

theorem sound3_3 : Sound 3 3 p3_3 := blank bound3_2

theorem sound3_4 : Sound 3 4 p3_4 :=
  row (k := 3) (p := p3_4) (Or.inr rfl) bound3_3
    (limitThree (r := 8) bound2_4) (by decide) sound3_3 check_3_4

theorem sound3_5 : Sound 3 5 p3_5 :=
  row (k := 4) (p := p3_5) (Or.inr rfl) bound3_4
    (limitThree (r := 13) bound2_5) (by decide) sound3_4 check_3_5

theorem sound3_6 : Sound 3 6 p3_6 :=
  row (k := 5) (p := p3_6) (Or.inr rfl) bound3_5
    (limitThree (r := 17) bound2_6) (by decide) sound3_5 check_3_6

theorem sound3_7 : Sound 3 7 p3_7 :=
  row (k := 6) (p := p3_7) (Or.inr rfl) bound3_6
    (limitThree (r := 23) bound2_7) (by decide) sound3_6 check_3_7

theorem sound3_8 : Sound 3 8 p3_8 :=
  row (k := 7) (p := p3_8) (Or.inr rfl) bound3_7
    (limitThree (r := 29) bound2_8) (by decide) sound3_7 check_3_8

theorem bound3_8 : Bound ![3,3,8] 186 :=
  finish (limitThree (r := 29) bound2_8) (sound3_8 186) (by decide +kernel)

theorem sound3_9 : Sound 3 9 p3_9 :=
  row (k := 8) (p := p3_9) (Or.inr rfl) bound3_8
    (limitThree (r := 36) bound2_9) (by decide) sound3_8 check_3_9

theorem bound3_9 : Bound ![3,3,9] 252 :=
  finish (limitThree (r := 36) bound2_9) (sound3_9 252) (by decide +kernel)

end LeapsInBounds.Proofs.JointDegree
