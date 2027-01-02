module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x0 : List ℕ := [303743343555072]
theorem y0 : batch 5 4 6 x0 = 2556 := by decide +kernel
def x1 : List ℕ := [585218303488512,866692206457344]
theorem y1 : batch 5 4 6 x1 = 3587 := by decide +kernel
def x2 : List ℕ := [1148098463691264,1425175393890816,1706650370339328]
theorem y2 : batch 5 4 6 x2 = 2164 := by decide +kernel
def x3 : List ℕ := [1988125347045888,2269600323756480]
theorem y3 : batch 5 4 6 x3 = 2829 := by decide +kernel
def x4 : List ℕ := [303880781984256,585355741917696]
theorem y4 : batch 5 4 6 x4 = 2859 := by decide +kernel
def x5 : List ℕ := [866829644886528,1148304621335040,1425381551534592,1706787808768512]
theorem y5 : batch 5 4 6 x5 = 2807 := by decide +kernel
def x6 : List ℕ := [1988262785475072,2269737762185664]
theorem y6 : batch 5 4 6 x6 = 2692 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
