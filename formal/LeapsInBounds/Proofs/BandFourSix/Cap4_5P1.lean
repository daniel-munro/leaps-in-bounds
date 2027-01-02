module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x7 : List ℕ := [295088983921152]
theorem y7 : batch 5 4 6 x7 = 1009 := by decide +kernel
def x8 : List ℕ := [576563943854592,853640874054144,1135115850502656]
theorem y8 : batch 5 4 6 x8 = 3549 := by decide +kernel
def x9 : List ℕ := [1416590827209216,1697997084443136,1979470987411968,2260945964122560]
theorem y9 : batch 5 4 6 x9 = 3667 := by decide +kernel
def x10 : List ℕ := [308214403711488,589689363644928,871164340093440]
theorem y10 : batch 5 4 6 x10 = 3697 := by decide +kernel
def x11 : List ℕ := [1152639316800000,1434045574033920,1711122504233472,1992596407202304]
theorem y11 : batch 5 4 6 x11 = 2270 := by decide +kernel
def x12 : List ℕ := [2274071383912896,295086869475840,576561845924352]
theorem y12 : batch 5 4 6 x12 = 2362 := by decide +kernel
def x13 : List ℕ := [853638776123904,1135113736057344]
theorem y13 : batch 5 4 6 x13 = 3399 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
