module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes72 : List ℕ := [90244333368]
theorem sum72 : totals nodes72 = 223 := by decide +kernel

def nodes73 : List ℕ := [60243557256]
theorem sum73 : totals nodes73 = 418 := by decide +kernel

def nodes74 : List ℕ := [82249460352]
theorem sum74 : totals nodes74 = 808 := by decide +kernel

def nodes75 : List ℕ := [22764281598]
theorem sum75 : totals nodes75 = 808 := by decide +kernel

def nodes76 : List ℕ := [44770184694]
theorem sum76 : totals nodes76 = 418 := by decide +kernel

def nodes77 : List ℕ := [14769408582]
theorem sum77 : totals nodes77 = 223 := by decide +kernel

def nodes78 : List ℕ := [36775311678]
theorem sum78 : totals nodes78 = 413 := by decide +kernel

def nodes79 : List ℕ := [69220978830, 91260899640]
theorem sum79 : totals nodes79 = 375 := by decide +kernel

def nodes80 : List ℕ := [45994613094]
theorem sum80 : totals nodes80 = 1444 := by decide +kernel

def nodes81 : List ℕ := [47215274022]
theorem sum81 : totals nodes81 = 457 := by decide +kernel

def nodes82 : List ℕ := [36261448326]
theorem sum82 : totals nodes82 = 847 := by decide +kernel

def nodes83 : List ℕ := [25311191814]
theorem sum83 : totals nodes83 = 442 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
