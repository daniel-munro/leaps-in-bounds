import LeapsInBounds.Proofs.ZSqRules

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Focus39
open LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

private theorem wide : width 39 254 7 := by decide

private def proof0 : Rule 39 254 :=
  let x := lead 39 254 7 0 1 (table []) (table [])
  x

theorem rule0 : Known 39 254 (table [0,6,5,4,3,2,1]) 19 :=
  collect wide proof0 _ _ 1 (by decide +kernel) (by decide +kernel)

private def proof1 : Rule 39 254 :=
  let x := lead 39 254 0 0 0 (table [0,0,0,0,0,0,0,1]) (table [])
  let x := plus x 6 true (spend rule0)
  x

theorem rule1 : Known 39 254 (table [0,0,0,0,0,0,0,1]) 28 :=
  collect wide proof1 _ _ 4 (by decide +kernel) (by decide +kernel)

private def proof2 : Rule 39 254 :=
  let x := lead 39 254 0 40 0 (table [0,0,0,0,0,0,0,4]) (table [])
  let x := plus x 20 true (spend rule0)
  let x := plus x 1 true (use_pair (table [0,0,0,0,0,5,5,4]) rule1)
  let x := plus x 1 true (use_pair (table [0,0,0,0,4,5,5,4]) rule1)
  x

theorem rule2 : Known 39 254 (table [0,0,0,0,0,0,0,1]) 26 :=
  collect wide proof2 _ _ 74 (by decide +kernel) (by decide +kernel)

private def proof3 : Rule 39 254 :=
  let x := lead 39 254 210 0 0 (table [0,0,0,0,0,0,0,63]) (table [0,0,0,0,0,0,0,21])
  let x := plus x 60 false (spend rule0)
  let x := plus x 360 true (spend rule0)
  let x := plus x 14 true (use_pair (table [0,0,0,0,0,5,5,3]) rule2)
  let x := plus x 7 true (use_pair (table [0,0,0,0,4,5,5,3]) rule2)
  x

theorem rule3 : Known 39 254 (table [0,0,0,0,0,0,0,1]) 24 :=
  collect wide proof3 _ _ 651 (by decide +kernel) (by decide +kernel)

private def proof4 : Rule 39 254 :=
  let x := lead 39 254 0 3920 0 (table [0,0,0,0,0,0,0,742]) (table [0,0,0,0,0,0,0,42])
  let x := plus x 260 false (spend rule0)
  let x := plus x 3660 true (spend rule0)
  let x := plus x 21 false (use_pair (table [0,0,0,0,4,5,4,3]) rule3)
  let x := plus x 364 true (use_pair (table [0,0,0,0,4,5,4,3]) rule3)
  let x := plus x 7 false (use_pair (table [0,0,0,0,0,4,4,3]) rule3)
  x

theorem rule4 : Known 39 254 (table [0,0,0,0,0,0,0,1]) 23 :=
  collect wide proof4 _ _ 9800 (by decide +kernel) (by decide +kernel)

private def proof5 : Rule 39 254 :=
  let x := lead 39 254 290 0 0 (table [0,0,0,0,0,0,0,42]) (table [0,0,0,0,0,0,0,16])
  let x := plus x 30 false (spend rule0)
  let x := plus x 260 true (spend rule0)
  let x := plus x 1 false (use_pair (table [0,0,0,0,4,5,4,3]) rule4)
  let x := plus x 21 true (use_pair (table [0,0,0,0,4,5,4,3]) rule4)
  let x := plus x 7 true (use_pair (table [0,0,0,0,0,4,4,3]) rule4)
  x

theorem rule5 : Known 39 254 (table [0,0,0,0,0,0,0,1]) 22 :=
  collect wide proof5 _ _ 754 (by decide +kernel) (by decide +kernel)

private def proof6 : Rule 39 254 :=
  let x := lead 39 254 8400 0 0 (table [0,0,0,0,0,0,0,1218]) (table [0,0,0,0,0,0,0,462])
  let x := plus x 860 false (spend rule0)
  let x := plus x 7540 true (spend rule0)
  let x := plus x 609 true (use_pair (table [0,0,0,0,4,5,4,3]) rule5)
  let x := plus x 28 false (use_pair (table [0,0,0,0,0,4,4,3]) rule5)
  let x := plus x 203 true (use_pair (table [0,0,0,0,0,4,4,3]) rule5)
  x

theorem rule6 : Known 39 254 (table [0,0,0,0,0,0,0,1]) 21 :=
  collect wide proof6 _ _ 22680 (by decide +kernel) (by decide +kernel)

private def proof7 : Rule 39 254 :=
  let x := lead 39 254 4340 0 0 (table [0,0,0,0,0,0,0,630]) (table [0,0,0,0,0,0,0,238])
  let x := plus x 440 false (spend rule0)
  let x := plus x 3900 true (spend rule0)
  let x := plus x 14 false (use_pair (table [0,0,0,0,4,5,4,3]) rule6)
  let x := plus x 315 true (use_pair (table [0,0,0,0,4,5,4,3]) rule6)
  let x := plus x 105 true (use_pair (table [0,0,0,0,0,4,4,3]) rule6)
  x

theorem rule7 : Known 39 254 (table [0,0,0,0,0,0,0,1]) 20 :=
  collect wide proof7 _ _ 12152 (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Focus39
