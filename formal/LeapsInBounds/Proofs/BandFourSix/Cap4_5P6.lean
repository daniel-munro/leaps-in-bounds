module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x42 : List ℕ := [1702189039882752,1983662942851584,2265137919562176,299418377789952]
theorem y42 : batch 5 4 6 x42 = 2967 := by decide +kernel
def x43 : List ℕ := [580893354496512,862368330945024,1139445261144576]
theorem y43 : batch 5 4 6 x43 = 2037 := by decide +kernel
def x44 : List ℕ := [1420851518378496]
theorem y44 : batch 5 4 6 x44 = 3380 := by decide +kernel
def x45 : List ℕ := [1702326478311936,1983800381280768,2265275357991360]
theorem y45 : batch 5 4 6 x45 = 2731 := by decide +kernel
def x46 : List ℕ := [290484879901056,567561810100608,848968067334528,1130443044041088]
theorem y46 : batch 5 4 6 x46 = 3202 := by decide +kernel
def x47 : List ℕ := [1411918020489600,1693392997200192,1974866900169024]
theorem y47 : batch 5 4 6 x47 = 3270 := by decide +kernel
def x48 : List ℕ := [2256341860102464,303610299691392,585016556925312]
theorem y48 : batch 5 4 6 x48 = 3685 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
