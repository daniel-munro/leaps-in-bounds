module
public import LeapsInBounds.Proofs.BandFourSix.Cap2_6P0

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap2_6
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
private def plan : List (List ℕ × ℕ) := [(x0,438)]
private theorem verified : BlockCounts (batch 6 2 2) plan :=
  ⟨y0,True.intro⟩
private theorem cover : starts 6 2 2 = plan.flatMap Prod.fst := by decide +kernel
theorem cap : H 1 5 = 876 :=
  close 5 1 2 876 plan (by decide +kernel) (by decide +kernel)
    (by decide +kernel) cover verified (by decide +kernel)
end LeapsInBounds.Proofs.BandFourSix.Small.Cap2_6
