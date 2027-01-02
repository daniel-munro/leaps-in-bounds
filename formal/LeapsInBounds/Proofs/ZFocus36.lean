import LeapsInBounds.Proofs.ZSqRules

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Focus36
open LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

private theorem wide : width 36 224 7 := by decide

private def proof0 : Rule 36 224 :=
  let x := lead 36 224 525 553 168 (table [0,0,0,0,0,0,9,14]) (table [0,0,0,0,0,0,5])
  x

theorem rule0 : Known 36 224 (table [0,5,4,3,2,1]) 14 :=
  collect wide proof0 _ _ 80 (by decide +kernel) (by decide +kernel)

private def proof1 : Rule 36 224 :=
  let x := lead 36 224 0 1106 161 (table [0,0,0,0,0,0,18,28]) (table [0,0,0,0,0,0,10])
  let x := plus x 15 false (spend rule0)
  x

theorem rule1 : Known 36 224 (table [0,0,0,0,0,0,0,1]) 22 :=
  collect wide proof1 _ _ 175 (by decide +kernel) (by decide +kernel)

private def proof2 : Rule 36 224 :=
  let x := lead 36 224 3774 2820 1029 (table [0,0,0,0,0,0,0,84]) (table [])
  let x := plus x 6 false (use_pair (table [0,0,0,0,0,4,4,2]) rule1)
  let x := plus x 14 true (use_pair (table [0,0,0,0,0,4,4,2]) rule1)
  let x := plus x 1 true (use_pair (table [0,0,0,0,4,5,4,2]) rule1)
  x

theorem rule2 : Known 36 224 (table [0,1,1,1,1,1]) 11 :=
  collect wide proof2 _ _ 609 (by decide +kernel) (by decide +kernel)

private def proof3 : Rule 36 224 :=
  let x := lead 36 224 7 0 1 (table []) (table [])
  x

theorem rule3 : Known 36 224 (table [0,0,0,0,0,0,1]) 28 :=
  collect wide proof3 _ _ 1 (by decide +kernel) (by decide +kernel)

private def proof4 : Rule 36 224 :=
  let x := lead 36 224 1260 624 294 (table [0,0,0,0,0,0,0,24]) (table [])
  let x := plus x 36 true (spend rule2)
  let x := plus x 1 true (use_pair (table [0,0,0,0,0,4,4,2]) rule1)
  let x := plus x 5 true (use_pair (table [0,0,0,0,4,5,4,2]) rule1)
  x

theorem rule4 : Known 36 224 (table [0,5,4,3,2,1]) 11 :=
  collect wide proof4 _ _ 210 (by decide +kernel) (by decide +kernel)

private def proof5 : Rule 36 224 :=
  let x := lead 36 224 0 1560 210 (table [0,0,0,0,0,0,0,42]) (table [0,0,0,0,0,0,0,18])
  let x := plus x 36 false (spend rule2)
  let x := plus x 54 false (spend rule4)
  let x := plus x 7 true (use_pair (table [0,0,0,0,0,4,4,2]) rule1)
  let x := plus x 8 true (use_pair (table [0,0,0,0,4,5,4,2]) rule1)
  x

theorem rule5 : Known 36 224 (table [0,0,0,0,0,0,0,1]) 19 :=
  collect wide proof5 _ _ 525 (by decide +kernel) (by decide +kernel)

private def proof6 : Rule 36 224 :=
  let x := lead 36 224 1776 720 390 (table [0,0,0,0,0,0,0,24]) (table [0,0,0,0,0,0,0,2])
  let x := plus x 1 false (use_pair (table [0,0,0,0,4,4,3,2]) rule5)
  let x := plus x 12 true (use_pair (table [0,0,0,0,4,4,3,2]) rule5)
  x

theorem rule6 : Known 36 224 (table [0,5,4,3,2,1]) 8 :=
  collect wide proof6 _ _ 286 (by decide +kernel) (by decide +kernel)

private def proof7 : Rule 36 224 :=
  let x := lead 36 224 0 48 6 (table [0,0,0,0,0,0,0,2]) (table [])
  let x := plus x 2 true (spend rule6)
  let x := plus x 1 true (use_pair (table [0,0,0,0,4,4,3,2]) rule5)
  x

theorem rule7 : Known 36 224 (table [0,0,0,0,0,0,0,1]) 16 :=
  collect wide proof7 _ _ 24 (by decide +kernel) (by decide +kernel)

private def proof8 : Rule 36 224 :=
  let x := lead 36 224 4470 1620 957 (table [0,0,0,0,0,0,0,54]) (table [0,0,0,0,0,0,0,4])
  let x := plus x 2 false (use_pair (table [0,0,0,0,4,4,3,2]) rule7)
  let x := plus x 27 true (use_pair (table [0,0,0,0,4,4,3,2]) rule7)
  x

theorem rule8 : Known 36 224 (table [0,5,4,3,2,1]) 6 :=
  collect wide proof8 _ _ 725 (by decide +kernel) (by decide +kernel)

private def proof9 : Rule 36 224 :=
  let x := lead 36 224 0 276 38 (table [0,0,0,0,0,0,0,16]) (table [])
  let x := plus x 24 true (spend rule8)
  let x := plus x 1 true (use_pair (table [0,0,0,0,4,5,3,1]) rule7)
  let x := plus x 2 true (use_pair (table [0,0,0,0,4,4,3,1]) rule7)
  let x := plus x 2 true (use_pair (table [0,0,0,0,4,4,2,1]) rule7)
  x

theorem rule9 : Known 36 224 (table [0,0,0,0,0,0,0,1]) 14 :=
  collect wide proof9 _ _ 107 (by decide +kernel) (by decide +kernel)

private def proof10 : Rule 36 224 :=
  let x := lead 36 224 3270 1620 775 (table [0,0,0,0,0,0,0,60]) (table [0,0,0,0,0,0,0,20])
  let x := plus x 4 false (use_pair (table [0,0,0,3,4,4,2,1]) rule9)
  let x := plus x 6 true (use_pair (table [0,0,0,3,4,4,2,1]) rule9)
  let x := plus x 3 true (use_pair (table [0,0,0,0,4,5,3,1]) rule9)
  let x := plus x 12 true (use_pair (table [0,0,0,0,4,4,3,1]) rule9)
  x

theorem rule10 : Known 36 224 (table [0,5,4,3,2,1]) 5 :=
  collect wide proof10 _ _ 465 (by decide +kernel) (by decide +kernel)

private def proof11 : Rule 36 224 :=
  let x := lead 36 224 0 276 38 (table [0,0,0,0,0,0,0,16]) (table [])
  let x := plus x 24 true (spend rule10)
  let x := plus x 2 true (use_pair (table [0,0,0,3,4,4,2,1]) rule9)
  let x := plus x 1 true (use_pair (table [0,0,0,0,4,5,3,1]) rule9)
  let x := plus x 2 true (use_pair (table [0,0,0,0,4,4,3,1]) rule9)
  x

theorem rule11 : Known 36 224 (table [0,0,0,0,0,0,0,1]) 13 :=
  collect wide proof11 _ _ 117 (by decide +kernel) (by decide +kernel)

private def proof12 : Rule 36 224 :=
  let x := lead 36 224 24300 11232 5640 (table [0,0,0,0,0,0,0,468]) (table [0,0,0,0,0,0,0,96])
  let x := plus x 27 false (use_pair (table [0,0,0,0,4,3,2,1]) rule11)
  let x := plus x 102 true (use_pair (table [0,0,0,0,4,3,2,1]) rule11)
  let x := plus x 5 false (use_pair (table [0,0,0,3,4,4,2,1]) rule11)
  let x := plus x 78 true (use_pair (table [0,0,0,3,4,4,2,1]) rule11)
  let x := plus x 10 false (use_pair (table [0,0,0,3,4,2,2,1]) rule11)
  let x := plus x 48 true (use_pair (table [0,0,0,3,4,2,2,1]) rule11)
  let x := plus x 12 true (use_pair (table [0,0,0,0,3,0,2,1]) rule11)
  x

theorem rule12 : Known 36 224 (table [0,5,4,3,2,1]) 4 :=
  collect wide proof12 _ _ 3666 (by decide +kernel) (by decide +kernel)

private def proof13 : Rule 36 224 :=
  let x := lead 36 224 0 240 32 (table [0,0,0,0,0,0,0,16]) (table [])
  let x := plus x 24 true (spend rule12)
  let x := plus x 1 true (use_pair (table [0,0,0,0,4,5,2,1]) rule11)
  let x := plus x 3 true (use_pair (table [0,0,0,0,4,3,2,1]) rule11)
  let x := plus x 1 true (use_pair (table [0,0,0,3,4,4,2,1]) rule11)
  let x := plus x 3 true (use_pair (table [0,0,0,3,4,2,2,1]) rule11)
  x

theorem rule13 : Known 36 224 (table [0,0,0,0,0,0,0,1]) 12 :=
  collect wide proof13 _ _ 128 (by decide +kernel) (by decide +kernel)

private def proof14 : Rule 36 224 :=
  let x := lead 36 224 91800 41256 21168 (table [0,0,0,0,0,0,0,1719]) (table [0,0,0,0,0,0,0,297])
  let x := plus x 385 true (use_pair (table [0,0,0,0,4,3,2,1]) rule13)
  let x := plus x 144 false (use_pair (table [0,0,0,3,4,3,2,1]) rule13)
  let x := plus x 423 true (use_pair (table [0,0,0,3,4,3,2,1]) rule13)
  let x := plus x 9 false (use_pair (table [0,0,0,0,3,0,2,1]) rule13)
  let x := plus x 47 true (use_pair (table [0,0,0,0,3,0,2,1]) rule13)
  x

theorem rule14 : Known 36 224 (table [0,5,4,3,2,1]) 3 :=
  collect wide proof14 _ _ 14112 (by decide +kernel) (by decide +kernel)

private def proof15 : Rule 36 224 :=
  let x := lead 36 224 0 540 72 (table [0,0,0,0,0,0,0,36]) (table [])
  let x := plus x 54 true (spend rule14)
  let x := plus x 8 true (use_pair (table [0,0,0,0,4,3,2,1]) rule13)
  let x := plus x 9 true (use_pair (table [0,0,0,3,4,3,2,1]) rule13)
  let x := plus x 1 true (use_pair (table [0,0,0,0,3,0,2,1]) rule13)
  x

theorem rule15 : Known 36 224 (table [0,0,0,0,0,0,0,1]) 11 :=
  collect wide proof15 _ _ 306 (by decide +kernel) (by decide +kernel)

private def proof16 : Rule 36 224 :=
  let x := lead 36 224 7725377440 5351545651 2089743590 (table [0,0,0,0,0,0,0,222981069]) (table [0,0,0,0,0,0,0,71890726])
  let x := plus x 1437815 false (use_pair (table [0,0,0,3,4,0,2]) rule15)
  let x := plus x 698938 true (use_pair (table [0,0,0,3,4,0,2]) rule15)
  let x := plus x 21567218 false (use_pair (table [0,0,0,0,4,3,2]) rule15)
  let x := plus x 33988338 true (use_pair (table [0,0,0,0,4,3,2]) rule15)
  let x := plus x 5751258 false (use_pair (table [0,0,0,3,4,5,2,1]) rule15)
  let x := plus x 26300024 true (use_pair (table [0,0,0,3,4,5,2,1]) rule15)
  x

theorem rule16 : Known 36 224 (table [0,5,4,3,2,1]) 2 :=
  collect wide proof16 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof17 : Rule 36 224 :=
  let x := lead 36 224 0 84 12 (table [0,0,0,0,0,0,0,8]) (table [])
  let x := plus x 18 true (spend rule16)
  let x := plus x 1 true (use_pair (table [0,0,0,0,4,3,2]) rule15)
  let x := plus x 1 true (use_pair (table [0,0,0,0,4,4,2]) rule15)
  x

theorem rule17 : Known 36 224 (table [0,0,0,0,0,0,0,1]) 10 :=
  collect wide proof17 _ _ 36 (by decide +kernel) (by decide +kernel)

private def proof18 : Rule 36 224 :=
  let x := lead 36 224 4176 3312 1200 (table [0,0,0,0,0,0,0,138]) (table [0,0,0,0,0,0,0,54])
  let x := plus x 6 false (use_pair (table [0,0,0,0,3,2,2]) rule17)
  let x := plus x 2 true (use_pair (table [0,0,0,0,3,2,2]) rule17)
  let x := plus x 3 false (use_pair (table [0,0,0,0,4,5,2]) rule17)
  let x := plus x 13 true (use_pair (table [0,0,0,0,4,5,2]) rule17)
  let x := plus x 9 false (use_pair (table [0,0,0,0,4,4,2]) rule17)
  let x := plus x 15 true (use_pair (table [0,0,0,0,4,4,2]) rule17)
  x

theorem rule18 : Known 36 224 (table [0,5,4,3,2,1]) 1 :=
  collect wide proof18 _ _ 480 (by decide +kernel) (by decide +kernel)

private def proof19 : Rule 36 224 :=
  let x := lead 36 224 0 42 6 (table [0,0,0,0,0,0,0,4]) (table [])
  let x := plus x 9 true (spend rule18)
  let x := plus x 1 true (use_pair (table [0,0,0,0,4,4,2]) rule17)
  x

theorem rule19 : Known 36 224 (table [0,0,0,0,0,0,0,1]) 9 :=
  collect wide proof19 _ _ 19 (by decide +kernel) (by decide +kernel)

private def proof20 : Rule 36 224 :=
  let x := lead 36 224 2946 2400 858 (table [0,0,0,0,0,0,0,100]) (table [0,0,0,0,0,0,0,32])
  let x := plus x 3 false (use_pair (table [0,0,0,0,0,4,2]) rule19)
  let x := plus x 10 false (use_pair (table [0,0,0,0,0,3,2]) rule19)
  let x := plus x 20 true (use_pair (table [0,0,0,0,4,4,2]) rule19)
  x

theorem rule20 : Known 36 224 (table [0,1,1,1,1,1]) 0 :=
  collect wide proof20 _ _ 376 (by decide +kernel) (by decide +kernel)

private def proof21 : Rule 36 224 :=
  let x := lead 36 224 0 0 0 (table []) (table [0,0,0,0,0,0,0,4])
  let x := plus x 6 true (spend rule3)
  let x := plus x 36 false (spend rule20)
  let x := plus x 16 true (spend rule20)
  let x := plus x 1 true (use_pair (table [0,0,0,0,0,2,2]) rule19)
  x

theorem rule21 : Known 36 224 (table [0,0,0,0,0,0,0,1]) 8 :=
  collect wide proof21 _ _ 20 (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Focus36
