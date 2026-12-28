module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes108 : List ℕ := [68105941146]
theorem sum108 : totals nodes108 = 457 := by decide +kernel

def nodes109 : List ℕ := [24094333242]
theorem sum109 : totals nodes109 = 442 := by decide +kernel

def nodes110 : List ℕ := [78545903490]
theorem sum110 : totals nodes110 = 413 := by decide +kernel

def nodes111 : List ℕ := [69330369546]
theorem sum111 : totals nodes111 = 1444 := by decide +kernel

def nodes112 : List ℕ := [70551030474]
theorem sum112 : totals nodes112 = 418 := by decide +kernel

def nodes113 : List ℕ := [82183210434]
theorem sum113 : totals nodes113 = 1047 := by decide +kernel

def nodes114 : List ℕ := [67592077794]
theorem sum114 : totals nodes114 = 223 := by decide +kernel

def nodes115 : List ℕ := [59597204778]
theorem sum115 : totals nodes115 = 808 := by decide +kernel

def nodes116 : List ℕ := [67626089694]
theorem sum116 : totals nodes116 = 74 := by decide +kernel

def nodes117 : List ℕ := [71263396638]
theorem sum117 : totals nodes117 = 1134 := by decide +kernel

def nodes118 : List ℕ := [23922504756]
theorem sum118 : totals nodes118 = 1328 := by decide +kernel

def nodes119 : List ℕ := [78408092718]
theorem sum119 : totals nodes119 = 1429 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
