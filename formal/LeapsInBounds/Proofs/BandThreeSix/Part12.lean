module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes144 : List ℕ := [34566539418]
theorem sum144 : totals nodes144 = 284 := by decide +kernel

def nodes145 : List ℕ := [46198719378]
theorem sum145 : totals nodes145 = 340 := by decide +kernel

def nodes146 : List ℕ := [47419380306]
theorem sum146 : totals nodes146 = 599 := by decide +kernel

def nodes147 : List ℕ := [16163925552]
theorem sum147 : totals nodes147 = 380 := by decide +kernel

def nodes148 : List ℕ := [38203846362]
theorem sum148 : totals nodes148 = 340 := by decide +kernel

def nodes149 : List ℕ := [92655416610]
theorem sum149 : totals nodes149 = 915 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
