module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes0 : List ℕ := [12358325340]
theorem sum0 : totals nodes0 = 915 := by decide +kernel

def nodes1 : List ℕ := [66809895588]
theorem sum1 : totals nodes1 = 340 := by decide +kernel

def nodes2 : List ℕ := [88849816398]
theorem sum2 : totals nodes2 = 380 := by decide +kernel

def nodes3 : List ℕ := [57594361644]
theorem sum3 : totals nodes3 = 599 := by decide +kernel

def nodes4 : List ℕ := [58815022572]
theorem sum4 : totals nodes4 = 340 := by decide +kernel

def nodes5 : List ℕ := [70447202532]
theorem sum5 : totals nodes5 = 284 := by decide +kernel

def nodes6 : List ℕ := [13582753740]
theorem sum6 : totals nodes6 = 389 := by decide +kernel

def nodes7 : List ℕ := [35588656836]
theorem sum7 : totals nodes7 = 1342 := by decide +kernel

def nodes8 : List ℕ := [68034323988]
theorem sum8 : totals nodes8 = 599 := by decide +kernel

def nodes9 : List ℕ := [90074244798]
theorem sum9 : totals nodes9 = 1098 := by decide +kernel

def nodes10 : List ℕ := [57084067476]
theorem sum10 : totals nodes10 = 1342 := by decide +kernel

def nodes11 : List ℕ := [46130241780]
theorem sum11 : totals nodes11 = 389 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
