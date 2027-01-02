module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap2_6
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x0 : List ℕ := [17572096,34345216,50860288,67637440]
theorem y0 : batch 6 2 2 x0 = 438 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap2_6
