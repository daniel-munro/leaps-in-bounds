module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap3_6
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x0 : List ℕ := [73065320832]
theorem y0 : batch 6 3 4 x0 = 2858 := by decide +kernel
def x1 : List ℕ := [141784535424]
theorem y1 : batch 6 3 4 x1 = 3428 := by decide +kernel
def x2 : List ℕ := [210487234944,278132969856]
theorem y2 : batch 6 3 4 x2 = 2646 := by decide +kernel
def x3 : List ℕ := [346852442496]
theorem y3 : batch 6 3 4 x3 = 2750 := by decide +kernel
def x4 : List ℕ := [415571919168,73098867072]
theorem y4 : batch 6 3 4 x4 = 3213 := by decide +kernel
def x5 : List ℕ := [141818081664]
theorem y5 : batch 6 3 4 x5 = 3953 := by decide +kernel
def x6 : List ℕ := [210537554304,278183289216,346885988736]
theorem y6 : batch 6 3 4 x6 = 3555 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap3_6
