import LeapsInBounds.Proofs.TripleAllPrices
import LeapsInBounds.Proofs.TripleExclude

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

open LeapsInBounds.Proofs.CoveringDesignLift

/-- Two minimum-degree links cannot be completed with thirteen more blocks. -/
theorem proved_13_5_3 : LowerBound 13 5 3 34 := strengthen covered

theorem proved_14_6_4 : LowerBound 14 6 4 80 := pointDeletion proved_13_5_3
theorem proved_15_7_5 : LowerBound 15 7 5 172 := pointDeletion proved_14_6_4
theorem proved_16_8_6 : LowerBound 16 8 6 344 := pointDeletion proved_15_7_5


end LeapsInBounds.Proofs.TripleLinks
