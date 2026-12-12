module

public import LeapsInBounds.Proofs.CircleInTriangleFourteen

namespace LeapsInBounds.Proofs.CircleInTriangleFifteen
open LeapsInBounds.CircleInTriangle

/-- Deleting a disk preserves the enclosing triangle. -/
public theorem lower : RadicalLowerBound 15 [(8,1),(2,3)] 1 :=
  CircleInTriangleBasic.LowerBound.mono CircleInTriangleFourteen.lower (by decide)

end LeapsInBounds.Proofs.CircleInTriangleFifteen
