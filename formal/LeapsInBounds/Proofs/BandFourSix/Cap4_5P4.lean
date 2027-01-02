module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x28 : List ℕ := [299414016778752]
theorem y28 : batch 5 4 6 x28 = 2166 := by decide +kernel
def x29 : List ℕ := [580888976712192,862362879681024,1139439809880576]
theorem y29 : batch 5 4 6 x29 = 2976 := by decide +kernel
def x30 : List ℕ := [1420846067114496,1702321043821056,1983796020269568]
theorem y30 : batch 5 4 6 x30 = 3134 := by decide +kernel
def x31 : List ℕ := [2265270996980160,312539436569088,594014396502528]
theorem y31 : batch 5 4 6 x31 = 3579 := by decide +kernel
def x32 : List ℕ := [875488299471360,1156894556705280,1438369533411840,1719844509860352]
theorem y32 : batch 5 4 6 x32 = 2367 := by decide +kernel
def x33 : List ℕ := [1996921440059904,2278396416770496,303747638505984]
theorem y33 : batch 5 4 6 x33 = 3498 := by decide +kernel
def x34 : List ℕ := [585222598439424,866697575145984,1148103832379904]
theorem y34 : batch 5 4 6 x34 = 3492 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
