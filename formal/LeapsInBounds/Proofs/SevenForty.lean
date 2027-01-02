import LeapsInBounds.Proofs.SevenSparse
import LeapsInBounds.Proofs.SevenMinimum

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/-- The unconditional edge hypothesis in the sense of GY.LB. -/
theorem forty_edges : GY.LB 6 17 80 := minimum40 scarce12 scarce13

#print axioms forty_edges

end LeapsInBounds.Proofs.Seven
