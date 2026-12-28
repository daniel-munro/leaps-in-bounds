module
public import LeapsInBounds.Proofs.BandThreeSix.Base

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def nodes120 : List ℕ := [35588697534]
theorem sum120 : totals nodes120 = 747 := by decide +kernel

def nodes121 : List ℕ := [68034364686]
theorem sum121 : totals nodes121 = 253 := by decide +kernel

def nodes122 : List ℕ := [57084108174]
theorem sum122 : totals nodes122 = 1397 := by decide +kernel

def nodes123 : List ℕ := [46130282478]
theorem sum123 : totals nodes123 = 360 := by decide +kernel

def nodes124 : List ℕ := [47350943406]
theorem sum124 : totals nodes124 = 798 := by decide +kernel

def nodes125 : List ℕ := [46164294378]
theorem sum125 : totals nodes125 = 1680 := by decide +kernel

def nodes126 : List ℕ := [47384955306]
theorem sum126 : totals nodes126 = 427 := by decide +kernel

def nodes127 : List ℕ := [59017135266]
theorem sum127 : totals nodes127 = 1846 := by decide +kernel

def nodes128 : List ℕ := [24158589570]
theorem sum128 : totals nodes128 = 276 := by decide +kernel

def nodes129 : List ℕ := [56604256722]
theorem sum129 : totals nodes129 = 222 := by decide +kernel

def nodes130 : List ℕ := [60241563666]
theorem sum130 : totals nodes130 = 399 := by decide +kernel

def nodes131 : List ℕ := [82247466762]
theorem sum131 : totals nodes131 = 760 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSix
