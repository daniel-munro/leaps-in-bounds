import LeapsInBounds.Proofs.JointCutTwo
import LeapsInBounds.Proofs.SparseRecur
import LeapsInBounds.Proofs.RamseyThreeSix336Final

namespace LeapsInBounds.Proofs.JointDegree
open LeapsInBounds.Proofs.RamseyCounting LeapsInBounds.Proofs.RamseyPoints
set_option maxRecDepth 1000000
set_option maxHeartbeats 45000000

theorem bound2_2 : Bound ![3,2,2] 3 := two SparseTriangle.r32
theorem bound2_3 : Bound ![3,2,3] 6 := two (ofUpper2 upper_3_3)
theorem bound2_4 : Bound ![3,2,4] 9 := two (ofUpper2 upper_3_4)
theorem bound2_5 : Bound ![3,2,5] 14 := two (ofUpper2 upper_3_5)
theorem bound2_6 : Bound ![3,2,6] 18 := two (ofUpper2 upper_3_6)

theorem bound3_2 : Bound ![3,3,2] 6 := by
  apply perm (Equiv.swap 1 2)
  convert bound2_3 using 1
  funext i
  obtain rfl|rfl|rfl := three i
  all_goals rfl

theorem bound3_3 : Bound ![3,3,3] 17 := small_333
theorem bound3_4 : Bound ![3,3,4] 32 := small_334
theorem bound3_5 : Bound ![3,3,5] 57 := small_335
theorem bound3_6 : Bound ![3,3,6] 85 := c336.good

theorem bound3_7 : Bound ![3,3,7] 131 :=
  SparseTriangle.recur (t := 6) (a := 23) (b := 84)
    (SparseTriangle.r37 (ofUpper2 upper_3_3) (ofUpper2 upper_3_4)
      (ofUpper2 upper_3_5) (ofUpper2 upper_3_6)) bound3_6
    (by decide) (by decide) (by decide)

theorem sound2_3 : Sound 2 3 p2_3 := blank bound2_2

theorem sound2_4 : Sound 2 4 p2_4 :=
  row (k := 3) (p := p2_4) (Or.inl rfl) bound2_3
    (limitTwo 3) (by decide) sound2_3 check_2_4

theorem sound2_5 : Sound 2 5 p2_5 :=
  row (k := 4) (p := p2_5) (Or.inl rfl) bound2_4
    (limitTwo 4) (by decide) sound2_4 check_2_5

theorem sound2_6 : Sound 2 6 p2_6 :=
  row (k := 5) (p := p2_6) (Or.inl rfl) bound2_5
    (limitTwo 5) (by decide) sound2_5 check_2_6

theorem sound2_7 : Sound 2 7 p2_7 :=
  row (k := 6) (p := p2_7) (Or.inl rfl) bound2_6
    (limitTwo 6) (by decide) sound2_6 check_2_7

theorem bound2_7 : Bound ![3,2,7] 24 :=
  finish (limitTwo 6) (sound2_7 24) (by decide +kernel)

theorem sound2_8 : Sound 2 8 p2_8 :=
  row (k := 7) (p := p2_8) (Or.inl rfl) bound2_7
    (limitTwo 7) (by decide) sound2_7 check_2_8

theorem bound2_8 : Bound ![3,2,8] 30 :=
  finish (limitTwo 7) (sound2_8 30) (by decide +kernel)

theorem sound2_9 : Sound 2 9 p2_9 :=
  row (k := 8) (p := p2_9) (Or.inl rfl) bound2_8
    (limitTwo 8) (by decide) sound2_8 check_2_9

theorem bound2_9 : Bound ![3,2,9] 37 :=
  finish (limitTwo 8) (sound2_9 37) (by decide +kernel)

theorem sound2_10 : Sound 2 10 p2_10 :=
  row (k := 9) (p := p2_10) (Or.inl rfl) bound2_9
    (limitTwo 9) (by decide) sound2_9 check_2_10

theorem bound2_10 : Bound ![3,2,10] 44 :=
  finish (limitTwo 9) (sound2_10 44) (by decide +kernel)

theorem sound2_11 : Sound 2 11 p2_11 :=
  row (k := 10) (p := p2_11) (Or.inl rfl) bound2_10
    (limitTwo 10) (by decide) sound2_10 check_2_11

theorem bound2_11 : Bound ![3,2,11] 52 :=
  finish (limitTwo 10) (sound2_11 52) (by decide +kernel)

theorem sound2_12 : Sound 2 12 p2_12 :=
  row (k := 11) (p := p2_12) (Or.inl rfl) bound2_11
    (limitTwo 11) (by decide) sound2_11 check_2_12

theorem bound2_12 : Bound ![3,2,12] 61 :=
  finish (limitTwo 11) (sound2_12 61) (by decide +kernel)

theorem sound2_13 : Sound 2 13 p2_13 :=
  row (k := 12) (p := p2_13) (Or.inl rfl) bound2_12
    (limitTwo 12) (by decide) sound2_12 check_2_13

theorem bound2_13 : Bound ![3,2,13] 70 :=
  finish (limitTwo 12) (sound2_13 70) (by decide +kernel)

theorem sound2_14 : Sound 2 14 p2_14 :=
  row (k := 13) (p := p2_14) (Or.inl rfl) bound2_13
    (limitTwo 13) (by decide) sound2_13 check_2_14

theorem bound2_14 : Bound ![3,2,14] 79 :=
  finish (limitTwo 13) (sound2_14 79) (by decide +kernel)

theorem sound2_15 : Sound 2 15 p2_15 :=
  row (k := 14) (p := p2_15) (Or.inl rfl) bound2_14
    (limitTwo 14) (by decide) sound2_14 check_2_15

theorem bound2_15 : Bound ![3,2,15] 89 :=
  finish (limitTwo 14) (sound2_15 89) (by decide +kernel)

theorem sound2_16 : Sound 2 16 p2_16 :=
  row (k := 15) (p := p2_16) (Or.inl rfl) bound2_15
    (limitTwo 15) (by decide) sound2_15 check_2_16

theorem bound2_16 : Bound ![3,2,16] 100 :=
  finish (limitTwo 15) (sound2_16 100) (by decide +kernel)

end LeapsInBounds.Proofs.JointDegree
