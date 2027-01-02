module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap3_6
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x7 : List ℕ := [415605465408]
theorem y7 : batch 6 3 4 x7 = 2757 := by decide +kernel
def x8 : List ℕ := [72025645440,140745118080]
theorem y8 : batch 6 3 4 x8 = 2239 := by decide +kernel
def x9 : List ℕ := [208390852992]
theorem y9 : batch 6 3 4 x9 = 3764 := by decide +kernel
def x10 : List ℕ := [277110067584,345812767104,414532243776]
theorem y10 : batch 6 3 4 x10 = 3462 := by decide +kernel
def x11 : List ℕ := [70952431872]
theorem y11 : batch 6 3 4 x11 = 3674 := by decide +kernel
def x12 : List ℕ := [138598166784,207317639424,276037116096]
theorem y12 : batch 6 3 4 x12 = 3111 := by decide +kernel
def x13 : List ℕ := [344739815616]
theorem y13 : batch 6 3 4 x13 = 3437 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap3_6
