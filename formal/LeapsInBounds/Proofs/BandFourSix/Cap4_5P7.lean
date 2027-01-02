module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x49 : List ℕ := [866491533631872,1147966510080384,1425043440279936,1706518416990528]
theorem y49 : batch 5 4 6 x49 = 2313 := by decide +kernel
def x50 : List ℕ := [1987992319959360,2269467279892800,308349795836160]
theorem y50 : batch 5 4 6 x50 = 3657 := by decide +kernel
def x51 : List ℕ := [589824772542720,871299748991232,1152774725701824,1434248628670656,1711325558870208,1992731816104128]
theorem y51 : batch 5 4 6 x51 = 2628 := by decide +kernel
def x52 : List ℕ := [2274206776037568]
theorem y52 : batch 5 4 6 x52 = 1083 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
