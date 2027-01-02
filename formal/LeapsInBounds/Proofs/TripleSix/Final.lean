module
public import LeapsInBounds.Proofs.TripleSix.Lower
public import LeapsInBounds.Proofs.TripleSix.Rejected


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


open LeapsInBounds.CoveringDesign CoveringDesignLift

/-- A twenty-block covering would give a forbidden assignment of
extensions to the degree-nine points of one of the 107 possible links. -/
theorem lower_13_6_3 : LowerBound 13 6 3 21 :=
  lower_by_cases coveredAll

theorem lower_14_7_4 : LowerBound 14 7 4 42 :=
  pointDeletion lower_13_6_3

theorem lower_15_8_5 : LowerBound 15 8 5 79 :=
  pointDeletion lower_14_7_4

end LeapsInBounds.Proofs.TripleSix
