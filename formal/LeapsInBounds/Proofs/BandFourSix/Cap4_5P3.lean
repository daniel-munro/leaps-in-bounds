module
public import LeapsInBounds.Proofs.BandFourSix.Small

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
def x21 : List ℕ := [1134772370559360,1416247347265920,1697722323976512]
theorem y21 : batch 5 4 6 x21 = 2216 := by decide +kernel
def x22 : List ℕ := [1979196226945344,2260671186878784]
theorem y22 : batch 5 4 6 x22 = 3151 := by decide +kernel
def x23 : List ℕ := [294951645106560,576426621555072,853503551754624]
theorem y23 : batch 5 4 6 x23 = 3647 := by decide +kernel
def x24 : List ℕ := [1134909808988544,1416384785695104,1697859762405696]
theorem y24 : batch 5 4 6 x24 = 2063 := by decide +kernel
def x25 : List ℕ := [1979333665374528,2260808625307968]
theorem y25 : batch 5 4 6 x25 = 3351 := by decide +kernel
def x26 : List ℕ := [312679122612480,594154099060992,875629075767552,1157104052478144,1438577955446976,1719984212680896]
theorem y26 : batch 5 4 6 x26 = 3628 := by decide +kernel
def x27 : List ℕ := [1997061142880448,2278536102813888]
theorem y27 : batch 5 4 6 x27 = 2253 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
