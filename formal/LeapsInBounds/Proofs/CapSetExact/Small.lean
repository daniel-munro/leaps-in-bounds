import LeapsInBounds.Proofs.CapSetExact.Correspondence

namespace LeapsInBounds.Proofs.CapSetExact.Internal
open LeapsInBounds.Proofs.CapSetExact.CapMask LeapsInBounds.CapSet

/-- The four points of the binary square witness the plane lower bound. -/
theorem lowerTwo : LowerBound 2 4 :=
  lower_of_mask (m := 27) (by decide) (by decide)

/-- Kernel computation checks all 512 plane masks. -/
theorem upperTwo : UpperBound 2 4 := by
  apply upper_of_masks
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 4000000 in
  decide

/-- The graph of (x,y) ↦ x²+y² over the plane has nine points and no line. -/
theorem lowerThree : LowerBound 3 9 :=
  lower_of_mask (m := 113286145) (by decide) (by decide)

end LeapsInBounds.Proofs.CapSetExact.Internal
