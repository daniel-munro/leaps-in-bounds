module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes132 : List ℕ := [34330454604]
theorem sum132 : totals nodes132 = 1272 := by decide +kernel

def nodes133 : List ℕ := [56370375414]
theorem sum133 : totals nodes133 = 284 := by decide +kernel

def nodes134 : List ℕ := [45996647382]
theorem sum134 : totals nodes134 = 1272 := by decide +kernel

def nodes135 : List ℕ := [57628827342]
theorem sum135 : totals nodes135 = 380 := by decide +kernel

def nodes136 : List ℕ := [58849488270]
theorem sum136 : totals nodes136 = 1098 := by decide +kernel

def nodes137 : List ℕ := [57662839242]
theorem sum137 : totals nodes137 = 915 := by decide +kernel

def nodes138 : List ℕ := [58883500170]
theorem sum138 : totals nodes138 = 389 := by decide +kernel

def nodes139 : List ℕ := [47929674474]
theorem sum139 : totals nodes139 = 1342 := by decide +kernel

def nodes140 : List ℕ := [14939497152]
theorem sum140 : totals nodes140 = 1098 := by decide +kernel

def nodes141 : List ℕ := [36979417962]
theorem sum141 : totals nodes141 = 599 := by decide +kernel

def nodes142 : List ℕ := [69425085114]
theorem sum142 : totals nodes142 = 1342 := by decide +kernel

def nodes143 : List ℕ := [91430988210]
theorem sum143 : totals nodes143 = 389 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
