module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x35 : List ℕ := [1425180762579456,1706655739027968,1988129641996800,2269604618707392]
theorem y35 : batch 5 4 6 x35 = 3522 := by decide +kernel
def x36 : List ℕ := [303885076935168,585360036868608]
theorem y36 : batch 5 4 6 x36 = 3295 := by decide +kernel
def x37 : List ℕ := [866835013575168,1148309990023680,1425386920223232,1706793177457152]
theorem y37 : batch 5 4 6 x37 = 3033 := by decide +kernel
def x38 : List ℕ := [1988267080425984,2269742057136576,308074851869184,589549828575744,870956085809664]
theorem y38 : batch 5 4 6 x38 = 3587 := by decide +kernel
def x39 : List ℕ := [1152431045743104,1433904948711936,1710981878911488,1992456855360000,2273931832070592]
theorem y39 : batch 5 4 6 x39 = 2747 := by decide +kernel
def x40 : List ℕ := [299280939360768,580755916067328,862162173301248,1139239103500800]
theorem y40 : batch 5 4 6 x40 = 2355 := by decide +kernel
def x41 : List ℕ := [1420714079949312]
theorem y41 : batch 5 4 6 x41 = 2932 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
