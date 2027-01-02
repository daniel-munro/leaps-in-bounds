import LeapsInBounds.Proofs.ZSqRules

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Focus34
open LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

private theorem wide : width 34 206 7 := by decide

private def proof0 : Rule 34 206 :=
  let x := lead 34 206 120 105 36 (table [0,0,0,0,0,0,2,3]) (table [0,0,0,0,0,0,1])
  x

theorem rule0 : Known 34 206 (table [0,5,4,3,2,1]) 15 :=
  collect wide proof0 _ _ 15 (by decide +kernel) (by decide +kernel)

private def proof1 : Rule 34 206 :=
  let x := lead 34 206 0 19224 2900 (table [0,0,0,0,0,0,376,600]) (table [0,0,0,0,0,0,224])
  let x := plus x 628 false (spend rule0)
  let x := plus x 21 false (use_pair (table [0,0,0,0,0,0,0,3]) rule0)
  let x := plus x 12 true (use_pair (table [0,0,0,0,0,0,1,4]) rule0)
  x

theorem rule1 : Known 34 206 (table [0,0,0,0,0,0,0,1]) 17 :=
  collect wide proof1 _ _ 3832 (by decide +kernel) (by decide +kernel)

private def proof2 : Rule 34 206 :=
  let x := lead 34 206 4980 2580 1204 (table [0,0,0,0,0,0,0,100]) (table [0,0,0,0,0,0,0,12])
  let x := plus x 6 false (use_pair (table [0,0,0,0,4,4,3,1]) rule1)
  let x := plus x 15 true (use_pair (table [0,0,0,0,4,4,3,1]) rule1)
  let x := plus x 14 true (use_pair (table [0,0,0,0,4,4,2,1]) rule1)
  x

theorem rule2 : Known 34 206 (table [0,5,4,3,2,1]) 11 :=
  collect wide proof2 _ _ 770 (by decide +kernel) (by decide +kernel)

private def proof3 : Rule 34 206 :=
  let x := lead 34 206 0 276 38 (table [0,0,0,0,0,0,0,16]) (table [])
  let x := plus x 24 true (spend rule2)
  let x := plus x 3 true (use_pair (table [0,0,0,0,4,4,3,1]) rule1)
  let x := plus x 1 true (use_pair (table [0,0,0,0,4,4,2,1]) rule1)
  let x := plus x 1 true (use_pair (table [0,0,0,3,4,5,2,1]) rule1)
  x

theorem rule3 : Known 34 206 (table [0,0,0,0,0,0,0,1]) 13 :=
  collect wide proof3 _ _ 134 (by decide +kernel) (by decide +kernel)

private def proof4 : Rule 34 206 :=
  let x := lead 34 206 34860 13440 7728 (table [0,0,0,0,0,0,0,560]) (table [0,0,0,0,0,0,0,84])
  let x := plus x 140 true (use_pair (table [0,0,0,0,4,3,2,1]) rule3)
  let x := plus x 21 false (use_pair (table [0,0,0,3,4,4,2,1]) rule3)
  let x := plus x 80 true (use_pair (table [0,0,0,3,4,4,2,1]) rule3)
  let x := plus x 21 false (use_pair (table [0,0,0,3,4,2,2,1]) rule3)
  let x := plus x 60 true (use_pair (table [0,0,0,3,4,2,2,1]) rule3)
  x

theorem rule4 : Known 34 206 (table [0,5,4,3,2,1]) 9 :=
  collect wide proof4 _ _ 5474 (by decide +kernel) (by decide +kernel)

private def proof5 : Rule 34 206 :=
  let x := lead 34 206 0 540 72 (table [0,0,0,0,0,0,0,36]) (table [])
  let x := plus x 54 true (spend rule4)
  let x := plus x 8 true (use_pair (table [0,0,0,0,4,3,2,1]) rule3)
  let x := plus x 6 true (use_pair (table [0,0,0,3,4,4,2,1]) rule3)
  let x := plus x 3 true (use_pair (table [0,0,0,3,4,2,2,1]) rule3)
  let x := plus x 1 true (use_pair (table [0,0,0,0,3,0,2,1]) rule3)
  x

theorem rule5 : Known 34 206 (table [0,0,0,0,0,0,0,1]) 11 :=
  collect wide proof5 _ _ 360 (by decide +kernel) (by decide +kernel)

private def proof6 : Rule 34 206 :=
  let x := lead 34 206 58368 20688 12688 (table [0,0,0,0,0,0,0,862]) (table [0,0,0,0,0,0,0,114])
  let x := plus x 6 false (use_pair (table [0,0,0,0,3,1,2,1]) rule5)
  let x := plus x 55 true (use_pair (table [0,0,0,0,3,1,2,1]) rule5)
  let x := plus x 21 false (use_pair (table [0,0,0,0,4,3,2,1]) rule5)
  let x := plus x 162 true (use_pair (table [0,0,0,0,4,3,2,1]) rule5)
  let x := plus x 21 false (use_pair (table [0,0,0,3,4,4,2,1]) rule5)
  let x := plus x 162 true (use_pair (table [0,0,0,3,4,4,2,1]) rule5)
  let x := plus x 12 false (use_pair (table [0,0,0,3,4,2,2,1]) rule5)
  let x := plus x 49 true (use_pair (table [0,0,0,3,4,2,2,1]) rule5)
  x

theorem rule6 : Known 34 206 (table [0,5,4,3,2,1]) 8 :=
  collect wide proof6 _ _ 9272 (by decide +kernel) (by decide +kernel)

private def proof7 : Rule 34 206 :=
  let x := lead 34 206 0 240 32 (table [0,0,0,0,0,0,0,16]) (table [])
  let x := plus x 24 true (spend rule6)
  let x := plus x 1 true (use_pair (table [0,0,0,0,3,1,2,1]) rule5)
  let x := plus x 3 true (use_pair (table [0,0,0,0,4,3,2,1]) rule5)
  let x := plus x 3 true (use_pair (table [0,0,0,3,4,4,2,1]) rule5)
  let x := plus x 1 true (use_pair (table [0,0,0,3,4,2,2,1]) rule5)
  x

theorem rule7 : Known 34 206 (table [0,0,0,0,0,0,0,1]) 10 :=
  collect wide proof7 _ _ 176 (by decide +kernel) (by decide +kernel)

private def proof8 : Rule 34 206 :=
  let x := lead 34 206 1071720 282960 217260 (table [0,0,0,0,0,0,0,13650]) (table [0,0,0,0,0,0,0,1260])
  let x := plus x 497 true (use_pair (table [0,0,0,3,3,5,2,1]) rule7)
  let x := plus x 405 false (use_pair (table [0,0,0,3,3,3,1,1]) rule7)
  let x := plus x 2790 true (use_pair (table [0,0,0,3,3,3,1,1]) rule7)
  let x := plus x 90 false (use_pair (table [0,0,0,3,3,0,2,1]) rule7)
  let x := plus x 123 true (use_pair (table [0,0,0,3,3,0,2,1]) rule7)
  let x := plus x 225 false (use_pair (table [0,0,0,3,3,2,2,1]) rule7)
  let x := plus x 6520 true (use_pair (table [0,0,0,3,3,2,2,1]) rule7)
  x

theorem rule8 : Known 34 206 (table [0,5,4,3,2,1]) 7 :=
  collect wide proof8 _ _ 174660 (by decide +kernel) (by decide +kernel)

private def proof9 : Rule 34 206 :=
  let x := lead 34 206 0 648 84 (table [0,0,0,0,0,0,0,42]) (table [])
  let x := plus x 36 true (spend rule8)
  let x := plus x 3 true (use_pair (table [0,0,0,3,4,2,2,1]) rule7)
  let x := plus x 9 true (use_pair (table [0,0,0,3,3,3,1,1]) rule7)
  let x := plus x 2 true (use_pair (table [0,0,0,3,3,0,2,1]) rule7)
  let x := plus x 7 true (use_pair (table [0,0,0,3,3,3,2,1]) rule7)
  let x := plus x 9 true (use_pair (table [0,0,0,3,3,2,2,1]) rule7)
  x

theorem rule9 : Known 34 206 (table [0,0,0,0,0,0,0,1]) 9 :=
  collect wide proof9 _ _ 528 (by decide +kernel) (by decide +kernel)

private def proof10 : Rule 34 206 :=
  let x := lead 34 206 176400 86400 42600 (table [0,0,0,0,0,0,0,4920]) (table [0,0,0,0,0,0,0,1680])
  let x := plus x 360 true (use_pair (table [0,0,0,3,4,2,1]) rule9)
  let x := plus x 88 false (use_pair (table [0,0,0,3,3,5,1]) rule9)
  let x := plus x 55 true (use_pair (table [0,0,0,3,3,5,1]) rule9)
  let x := plus x 560 false (use_pair (table [0,0,0,3,3,2,1]) rule9)
  let x := plus x 1565 true (use_pair (table [0,0,0,3,3,2,1]) rule9)
  let x := plus x 300 true (use_pair (table [0,0,0,3,4,4,2]) rule9)
  let x := plus x 72 false (use_pair (table [0,0,0,3,4,0,1]) rule9)
  x

theorem rule10 : Known 34 206 (table [0,5,4,3,2,1]) 6 :=
  collect wide proof10 _ _ 24600 (by decide +kernel) (by decide +kernel)

private def proof11 : Rule 34 206 :=
  let x := lead 34 206 0 504 72 (table [0,0,0,0,0,0,0,66]) (table [])
  let x := plus x 108 true (spend rule10)
  let x := plus x 1 true (use_pair (table [0,0,0,3,4,2,1]) rule9)
  let x := plus x 21 true (use_pair (table [0,0,0,3,3,2,1]) rule9)
  let x := plus x 3 true (use_pair (table [0,0,0,3,4,4,2]) rule9)
  let x := plus x 3 true (use_pair (table [0,0,2,2,4,0,1]) rule9)
  let x := plus x 2 true (use_pair (table [0,0,2,3,4,5,1]) rule9)
  x

theorem rule11 : Known 34 206 (table [0,0,0,0,0,0,0,1]) 8 :=
  collect wide proof11 _ _ 354 (by decide +kernel) (by decide +kernel)

private def proof12 : Rule 34 206 :=
  let x := lead 34 206 7824 3696 1872 (table [0,0,0,0,0,0,0,218]) (table [0,0,0,0,0,0,0,70])
  let x := plus x 5 false (use_pair (table [0,0,0,3,4,0,1]) rule11)
  let x := plus x 2 true (use_pair (table [0,0,0,3,4,0,1]) rule11)
  let x := plus x 5 false (use_pair (table [0,0,0,3,4,3,1]) rule11)
  let x := plus x 15 false (use_pair (table [0,0,0,3,3,3,1]) rule11)
  let x := plus x 5 false (use_pair (table [0,0,0,2,3,1,1]) rule11)
  let x := plus x 24 true (use_pair (table [0,0,0,2,3,1,1]) rule11)
  let x := plus x 88 true (use_pair (table [0,0,0,3,3,2,1]) rule11)
  x

theorem rule12 : Known 34 206 (table [0,5,4,3,2,1]) 5 :=
  collect wide proof12 _ _ 1104 (by decide +kernel) (by decide +kernel)

private def proof13 : Rule 34 206 :=
  let x := lead 34 206 0 504 72 (table [0,0,0,0,0,0,0,72]) (table [])
  let x := plus x 120 true (spend rule12)
  let x := plus x 5 true (use_pair (table [0,0,0,3,3,0,1]) rule11)
  let x := plus x 1 true (use_pair (table [0,0,0,3,3,3,1]) rule11)
  let x := plus x 27 true (use_pair (table [0,0,0,3,3,2,1]) rule11)
  let x := plus x 3 true (use_pair (table [0,0,2,3,4,5,1]) rule11)
  x

theorem rule13 : Known 34 206 (table [0,0,0,0,0,0,0,1]) 7 :=
  collect wide proof13 _ _ 396 (by decide +kernel) (by decide +kernel)

private def proof14 : Rule 34 206 :=
  let x := lead 34 206 116406 51552 27342 (table [0,0,0,0,0,0,0,3036]) (table [0,0,0,0,0,0,0,870])
  let x := plus x 135 false (use_pair (table [0,0,0,3,4,3,1]) rule13)
  let x := plus x 222 true (use_pair (table [0,0,0,3,4,3,1]) rule13)
  let x := plus x 90 false (use_pair (table [0,0,0,3,3,0,1]) rule13)
  let x := plus x 105 false (use_pair (table [0,0,0,3,3,2,1]) rule13)
  let x := plus x 1234 true (use_pair (table [0,0,0,3,3,2,1]) rule13)
  let x := plus x 92 true (use_pair (table [0,0,0,3,0,3,1]) rule13)
  let x := plus x 75 false (use_pair (table [0,0,0,3,2,3,1]) rule13)
  x

theorem rule14 : Known 34 206 (table [0,5,4,3,2,1]) 4 :=
  collect wide proof14 _ _ 16926 (by decide +kernel) (by decide +kernel)

private def proof15 : Rule 34 206 :=
  let x := lead 34 206 0 1260 180 (table [0,0,0,0,0,0,0,210]) (table [])
  let x := plus x 390 true (spend rule14)
  let x := plus x 11 true (use_pair (table [0,0,0,3,4,5,1]) rule13)
  let x := plus x 9 true (use_pair (table [0,0,0,3,3,0,1]) rule13)
  let x := plus x 70 true (use_pair (table [0,0,0,3,3,2,1]) rule13)
  x

theorem rule15 : Known 34 206 (table [0,0,0,0,0,0,0,1]) 6 :=
  collect wide proof15 _ _ 1140 (by decide +kernel) (by decide +kernel)

private def proof16 : Rule 34 206 :=
  let x := lead 34 206 4160 1920 992 (table [0,0,0,0,0,0,0,112]) (table [0,0,0,0,0,0,0,32])
  let x := plus x 16 true (use_pair (table [0,0,0,3,4,3,1]) rule15)
  let x := plus x 9 true (use_pair (table [0,0,0,3,3,0,1]) rule15)
  let x := plus x 5 true (use_pair (table [0,0,0,3,3,4,1]) rule15)
  let x := plus x 16 false (use_pair (table [0,0,0,3,3,2,1]) rule15)
  let x := plus x 18 true (use_pair (table [0,0,0,3,3,2,1]) rule15)
  x

theorem rule16 : Known 34 206 (table [0,1,1,1,1,1]) 3 :=
  collect wide proof16 _ _ 624 (by decide +kernel) (by decide +kernel)

private def proof17 : Rule 34 206 :=
  let x := lead 34 206 16560 10800 4500 (table [0,0,0,0,0,0,0,570]) (table [0,0,0,0,0,0,0,1380])
  let x := plus x 1380 false (spend rule16)
  let x := plus x 18 true (use_pair (table [0,0,0,3,3,0,1]) rule15)
  let x := plus x 47 true (use_pair (table [0,0,0,0,3,5,1]) rule15)
  let x := plus x 115 true (use_pair (table [0,0,0,3,3,2,1]) rule15)
  let x := plus x 690 true (use_pair (table [0,0,0,0,0,0,0,1]) rule16)
  x

theorem rule17 : Known 34 206 (table [0,0,0,0,0,1]) 2 :=
  collect wide proof17 _ _ 2760 (by decide +kernel) (by decide +kernel)

private def proof18 : Rule 34 206 :=
  let x := lead 34 206 1190784 551040 284256 (table [0,0,0,0,0,0,0,32144]) (table [0,0,0,0,0,0,0,10192])
  let x := plus x 1456 false (use_pair (table [0,0,0,3,4,3,1]) rule15)
  let x := plus x 624 false (use_pair (table [0,0,0,3,3,0,1]) rule15)
  let x := plus x 2009 true (use_pair (table [0,0,0,3,3,0,1]) rule15)
  let x := plus x 3157 true (use_pair (table [0,0,0,3,3,4,1]) rule15)
  let x := plus x 2288 false (use_pair (table [0,0,0,3,3,2,1]) rule15)
  let x := plus x 8610 true (use_pair (table [0,0,0,3,3,2,1]) rule15)
  x

theorem rule18 : Known 34 206 (table [0,5,4,3,2,1]) 3 :=
  collect wide proof18 _ _ 169344 (by decide +kernel) (by decide +kernel)

private def proof19 : Rule 34 206 :=
  let x := lead 34 206 0 672 96 (table [0,0,0,0,0,0,0,112]) (table [])
  let x := plus x 208 true (spend rule18)
  let x := plus x 7 true (use_pair (table [0,0,0,3,3,0,1]) rule15)
  let x := plus x 11 true (use_pair (table [0,0,0,3,3,4,1]) rule15)
  let x := plus x 30 true (use_pair (table [0,0,0,3,3,2,1]) rule15)
  x

theorem rule19 : Known 34 206 (table [0,0,0,0,0,0,0,1]) 5 :=
  collect wide proof19 _ _ 656 (by decide +kernel) (by decide +kernel)

private def proof20 : Rule 34 206 :=
  let x := lead 34 206 6 0 1 (table []) (table [])
  let x := plus x 1 false (spend rule17)
  let x := plus x 1 false (spend rule19)
  x

theorem rule20 : Known 34 206 (table [0,1,1,1,1,1]) 2 :=
  collect wide proof20 _ _ 2 (by decide +kernel) (by decide +kernel)

private def proof21 : Rule 34 206 :=
  let x := lead 34 206 336 400 122 (table [0,0,0,0,0,0,0,18]) (table [0,0,0,0,0,0,0,62])
  let x := plus x 68 false (spend rule18)
  let x := plus x 31 false (spend rule20)
  let x := plus x 2 true (use_pair (table [0,0,0,3,4,5,1]) rule19)
  let x := plus x 31 true (use_pair (table [0,0,0,0,0,0,0,1]) rule20)
  x

theorem rule21 : Known 34 206 (table [0,0,0,0,0,1]) 1 :=
  collect wide proof21 _ _ 124 (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Focus34
