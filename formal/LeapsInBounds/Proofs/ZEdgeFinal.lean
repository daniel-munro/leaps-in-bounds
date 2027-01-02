module

public import LeapsInBounds.Proofs.ZEdgeMain
public import LeapsInBounds.Proofs.ZEdgeTwelve

@[expose] public section
namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

/-- A bipartite graph with 18 vertices on each side and at least 237
edges contains a complete bipartite graph with five vertices on each side. -/
theorem upper_18_5 : UpperBound 18 5 236 :=
  upper_18_5_of_smaller eleven twelve seventeen

#print axioms upper_18_5

end LeapsInBounds.Proofs.EdgeNeighborhood
