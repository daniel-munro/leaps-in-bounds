module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap3_6
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x14 : List ℕ := [413459030208]
theorem y14 : batch 6 3 4 x14 = 1700 := by decide +kernel
def x15 : List ℕ := [74156875968,142876348608]
theorem y15 : batch 6 3 4 x15 = 3228 := by decide +kernel
def x16 : List ℕ := [211595825280,280298524800]
theorem y16 : batch 6 3 4 x16 = 2099 := by decide +kernel
def x17 : List ℕ := [347944259712]
theorem y17 : batch 6 3 4 x17 = 1901 := by decide +kernel
def x18 : List ℕ := [416663474304]
theorem y18 : batch 6 3 4 x18 = 2237 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap3_6
