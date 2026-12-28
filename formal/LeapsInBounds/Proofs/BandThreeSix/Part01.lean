module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes12 : List ℕ := [47350902708]
theorem sum12 : totals nodes12 = 915 := by decide +kernel

def nodes13 : List ℕ := [46164253680]
theorem sum13 : totals nodes13 = 1098 := by decide +kernel

def nodes14 : List ℕ := [47384914608]
theorem sum14 : totals nodes14 = 380 := by decide +kernel

def nodes15 : List ℕ := [59017094568]
theorem sum15 : totals nodes15 = 1272 := by decide +kernel

def nodes16 : List ℕ := [48643366536]
theorem sum16 : totals nodes16 = 284 := by decide +kernel

def nodes17 : List ℕ := [70683287346]
theorem sum17 : totals nodes17 = 1272 := by decide +kernel

def nodes18 : List ℕ := [22766275188]
theorem sum18 : totals nodes18 = 760 := by decide +kernel

def nodes19 : List ℕ := [44772178284]
theorem sum19 : totals nodes19 = 399 := by decide +kernel

def nodes20 : List ℕ := [48409485228]
theorem sum20 : totals nodes20 = 222 := by decide +kernel

def nodes21 : List ℕ := [80855152380]
theorem sum21 : totals nodes21 = 276 := by decide +kernel

def nodes22 : List ℕ := [45996606684]
theorem sum22 : totals nodes22 = 1846 := by decide +kernel

def nodes23 : List ℕ := [57628786644]
theorem sum23 : totals nodes23 = 427 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
