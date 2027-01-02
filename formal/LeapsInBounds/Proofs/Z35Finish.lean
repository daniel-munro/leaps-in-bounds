import LeapsInBounds.Proofs.Z35Counts
import LeapsInBounds.Proofs.Z35Obstruct

/-!
A small arithmetic certificate for the upper bound in J. Gan,
Two exact Zarankiewicz numbers for rectangle-free squares of orders
34 and 35 (Hexagon 2612.11180v1). All arithmetic tests are reduced
by the Lean kernel. The lower construction is by pinetail-a.
-/
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private theorem ordered {M : Grid} (H : Candidate M)
    (le : pop (flipBoard M) ≤ pop M) : False := by
  rcases classified H le with r|r|r|r|r|r|r|r
  · exact exclude6 H r.1 r.2
  · exact casen7_7 H r.1 r.2
  · exact casen8_8 H r.1 r.2
  · exact casen9_8 H r.1 r.2
  · exact exclude9 H r.1 r.2
  · exact casen10_8 H r.1 r.2
  · exact casen10_9 H r.1 r.2
  · exact casen10_10 H r.1 r.2

theorem upper : UpperBound 35 2 213 := by
  intro M a
  by_contra! w
  have H : Candidate M := ⟨a,by omega⟩
  rcases le_total (pop (flipBoard M)) (pop M) with q|q
  · exact ordered H q
  · exact ordered (reverse H) q

#print axioms upper

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
