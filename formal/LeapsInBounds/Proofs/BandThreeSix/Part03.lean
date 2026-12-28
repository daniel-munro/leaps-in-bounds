module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes36 : List ℕ := [22830531516]
theorem sum36 : totals nodes36 = 1047 := by decide +kernel

def nodes37 : List ℕ := [34462711476]
theorem sum37 : totals nodes37 = 418 := by decide +kernel

def nodes38 : List ℕ := [35683372404]
theorem sum38 : totals nodes38 = 1444 := by decide +kernel

def nodes39 : List ℕ := [26467838460]
theorem sum39 : totals nodes39 = 413 := by decide +kernel

def nodes40 : List ℕ := [80919408708]
theorem sum40 : totals nodes40 = 442 := by decide +kernel

def nodes41 : List ℕ := [36907800804]
theorem sum41 : totals nodes41 = 457 := by decide +kernel

def nodes42 : List ℕ := [58913703900]
theorem sum42 : totals nodes42 = 847 := by decide +kernel

def nodes43 : List ℕ := [25957544292]
theorem sum43 : totals nodes43 = 301 := by decide +kernel

def nodes44 : List ℕ := [80409114540]
theorem sum44 : totals nodes44 = 810 := by decide +kernel

def nodes45 : List ℕ := [15583816260]
theorem sum45 : totals nodes45 = 259 := by decide +kernel

def nodes46 : List ℕ := [92075307318]
theorem sum46 : totals nodes46 = 788 := by decide +kernel

def nodes47 : List ℕ := [34326675504]
theorem sum47 : totals nodes47 = 1846 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
