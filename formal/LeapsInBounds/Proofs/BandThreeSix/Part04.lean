module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes48 : List ℕ := [35547336432]
theorem sum48 : totals nodes48 = 399 := by decide +kernel

def nodes49 : List ℕ := [47179516392]
theorem sum49 : totals nodes49 = 1429 := by decide +kernel

def nodes50 : List ℕ := [24593510736]
theorem sum50 : totals nodes50 = 760 := by decide +kernel

def nodes51 : List ℕ := [36259702596]
theorem sum51 : totals nodes51 = 1328 := by decide +kernel

def nodes52 : List ℕ := [25885974564]
theorem sum52 : totals nodes52 = 276 := by decide +kernel

def nodes53 : List ℕ := [47925895374]
theorem sum53 : totals nodes53 = 747 := by decide +kernel

def nodes54 : List ℕ := [14935718052]
theorem sum54 : totals nodes54 = 1680 := by decide +kernel

def nodes55 : List ℕ := [69421306014]
theorem sum55 : totals nodes55 = 1397 := by decide +kernel

def nodes56 : List ℕ := [91427209110]
theorem sum56 : totals nodes56 = 360 := by decide +kernel

def nodes57 : List ℕ := [25375680396]
theorem sum57 : totals nodes57 = 222 := by decide +kernel

def nodes58 : List ℕ := [47415601206]
theorem sum58 : totals nodes58 = 253 := by decide +kernel

def nodes59 : List ℕ := [16160146452]
theorem sum59 : totals nodes59 = 427 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
