module

public import LeapsInBounds.Statements.KissingNumber
import LeapsInBounds.Proofs.K11.Data

public section

namespace LeapsInBounds.KissingNumber

/-- The 604-point construction of Bianchi, Kwon, Pappu and Zou, verified by sign orbits. -/
theorem lower604 : LowerBound 11 604 := by
  rw [← Kissing11Field.certificateCount]
  exact Kissing11Field.of_groups _ Kissing11Field.certificateGood

end LeapsInBounds.KissingNumber
