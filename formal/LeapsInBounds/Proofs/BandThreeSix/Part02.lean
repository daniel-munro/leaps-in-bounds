module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes24 : List ℕ := [58849447572]
theorem sum24 : totals nodes24 = 1680 := by decide +kernel

def nodes25 : List ℕ := [57662798544]
theorem sum25 : totals nodes25 = 798 := by decide +kernel

def nodes26 : List ℕ := [58883459472]
theorem sum26 : totals nodes26 = 360 := by decide +kernel

def nodes27 : List ℕ := [47929633776]
theorem sum27 : totals nodes27 = 1397 := by decide +kernel

def nodes28 : List ℕ := [36979377264]
theorem sum28 : totals nodes28 = 253 := by decide +kernel

def nodes29 : List ℕ := [69425044416]
theorem sum29 : totals nodes29 = 747 := by decide +kernel

def nodes30 : List ℕ := [26605649232]
theorem sum30 : totals nodes30 = 1429 := by decide +kernel

def nodes31 : List ℕ := [81091237194]
theorem sum31 : totals nodes31 = 1328 := by decide +kernel

def nodes32 : List ℕ := [33750345312]
theorem sum32 : totals nodes32 = 1134 := by decide +kernel

def nodes33 : List ℕ := [37387652256]
theorem sum33 : totals nodes33 = 74 := by decide +kernel

def nodes34 : List ℕ := [45416537172]
theorem sum34 : totals nodes34 = 808 := by decide +kernel

def nodes35 : List ℕ := [37421664156]
theorem sum35 : totals nodes35 = 223 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
