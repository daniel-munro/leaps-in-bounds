module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes60 : List ℕ := [92651637510]
theorem sum60 : totals nodes60 = 798 := by decide +kernel

def nodes61 : List ℕ := [23924498346]
theorem sum61 : totals nodes61 = 1134 := by decide +kernel

def nodes62 : List ℕ := [78410086308]
theorem sum62 : totals nodes62 = 1047 := by decide +kernel

def nodes63 : List ℕ := [35556678306]
theorem sum63 : totals nodes63 = 259 := by decide +kernel

def nodes64 : List ℕ := [35590690206]
theorem sum64 : totals nodes64 = 788 := by decide +kernel

def nodes65 : List ℕ := [47256882984]
theorem sum65 : totals nodes65 = 810 := by decide +kernel

def nodes66 : List ℕ := [79702550136]
theorem sum66 : totals nodes66 = 442 := by decide +kernel

def nodes67 : List ℕ := [68752293624]
theorem sum67 : totals nodes67 = 847 := by decide +kernel

def nodes68 : List ℕ := [57798467928]
theorem sum68 : totals nodes68 = 457 := by decide +kernel

def nodes69 : List ℕ := [59019128856]
theorem sum69 : totals nodes69 = 1444 := by decide +kernel

def nodes70 : List ℕ := [13752842310, 35792763120]
theorem sum70 : totals nodes70 = 375 := by decide +kernel

def nodes71 : List ℕ := [68238430272]
theorem sum71 : totals nodes71 = 413 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
