module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes96 : List ℕ := [57087846576]
theorem sum96 : totals nodes96 = 747 := by decide +kernel

def nodes97 : List ℕ := [79127767386]
theorem sum97 : totals nodes97 = 276 := by decide +kernel

def nodes98 : List ℕ := [68754039354]
theorem sum98 : totals nodes98 = 1328 := by decide +kernel

def nodes99 : List ℕ := [80420231214]
theorem sum99 : totals nodes99 = 760 := by decide +kernel

def nodes100 : List ℕ := [57834225558]
theorem sum100 : totals nodes100 = 1429 := by decide +kernel

def nodes101 : List ℕ := [69466405518]
theorem sum101 : totals nodes101 = 399 := by decide +kernel

def nodes102 : List ℕ := [70687066446]
theorem sum102 : totals nodes102 = 1846 := by decide +kernel

def nodes103 : List ℕ := [12938434632]
theorem sum103 : totals nodes103 = 788 := by decide +kernel

def nodes104 : List ℕ := [89429925690]
theorem sum104 : totals nodes104 = 259 := by decide +kernel

def nodes105 : List ℕ := [24604627410]
theorem sum105 : totals nodes105 = 810 := by decide +kernel

def nodes106 : List ℕ := [79056197658]
theorem sum106 : totals nodes106 = 301 := by decide +kernel

def nodes107 : List ℕ := [46100038050]
theorem sum107 : totals nodes107 = 847 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
