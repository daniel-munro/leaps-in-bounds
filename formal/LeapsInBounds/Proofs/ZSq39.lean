import LeapsInBounds.Proofs.ZNineLift
import LeapsInBounds.Proofs.ZNineVerify

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Square39
open Nine Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000

theorem upper : UpperBound 39 2 253 := by
  intro M f
  by_contra! large
  have h : Full M := ⟨f,by omega⟩
  obtain ⟨C⟩ := layout h
  exact Nine.contradiction h C (paired C.norm all_checks)

#print axioms upper
end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Square39
