module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes84 : List ℕ := [57756858966]
theorem sum84 : totals nodes84 = 810 := by decide +kernel

def nodes85 : List ℕ := [69423051744]
theorem sum85 : totals nodes85 = 788 := by decide +kernel

def nodes86 : List ℕ := [69457063644]
theorem sum86 : totals nodes86 = 259 := by decide +kernel

def nodes87 : List ℕ := [26603655642]
theorem sum87 : totals nodes87 = 1047 := by decide +kernel

def nodes88 : List ℕ := [81089243604]
theorem sum88 : totals nodes88 = 1134 := by decide +kernel

def nodes89 : List ℕ := [12362104440]
theorem sum89 : totals nodes89 = 798 := by decide +kernel

def nodes90 : List ℕ := [88853595498]
theorem sum90 : totals nodes90 = 427 := by decide +kernel

def nodes91 : List ℕ := [57598140744]
theorem sum91 : totals nodes91 = 253 := by decide +kernel

def nodes92 : List ℕ := [79638061554]
theorem sum92 : totals nodes92 = 222 := by decide +kernel

def nodes93 : List ℕ := [13586532840]
theorem sum93 : totals nodes93 = 360 := by decide +kernel

def nodes94 : List ℕ := [35592435936]
theorem sum94 : totals nodes94 = 1397 := by decide +kernel

def nodes95 : List ℕ := [90078023898]
theorem sum95 : totals nodes95 = 1680 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
