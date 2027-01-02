module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x14 : List ℕ := [1416587639026176,1697993896260096,1979468872966656,2260943849677248,290622284775936,567699214975488,849174191424000]
theorem y14 : batch 5 4 6 x14 = 3515 := by decide +kernel
def x15 : List ℕ := [1130649168130560,1412055425364480]
theorem y15 : batch 5 4 6 x15 = 3298 := by decide +kernel
def x16 : List ℕ := [1693530385297920,1975004288266752,2256479264977344,303747704566272]
theorem y16 : batch 5 4 6 x16 = 3433 := by decide +kernel
def x17 : List ℕ := [585222681014784,866697657721344,1148103914955264]
theorem y17 : batch 5 4 6 x17 = 1322 := by decide +kernel
def x18 : List ℕ := [1425180845154816]
theorem y18 : batch 5 4 6 x18 = 3032 := by decide +kernel
def x19 : List ℕ := [1706655805088256,1988129708057088,2269604684767680]
theorem y19 : batch 5 4 6 x19 = 2515 := by decide +kernel
def x20 : List ℕ := [294814206677376,576220463911296,853297394110848]
theorem y20 : batch 5 4 6 x20 = 2991 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
