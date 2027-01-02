import LeapsInBounds.Proofs.ZFortyLift
import LeapsInBounds.Proofs.ZFortyColors

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

/-- A putative 265-edge graph gives a reduced Latin square with a
fourth disjoint triple at a cell where only three are possible. -/
theorem upper : UpperBound 40 2 264 := by
  intro M free
  by_contra! large
  have h : Full M := ⟨free,by omega⟩
  obtain ⟨C⟩ := layout h
  exact contradiction h C (bad_square C.norm)

#print axioms upper

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
