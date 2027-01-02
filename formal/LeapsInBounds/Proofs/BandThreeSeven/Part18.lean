module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u126 : List ℕ := [296445795580707623616,378284922065394086592,525840860187841540800]
theorem v126 : (u126.map calcOne).sum = 1267 := by decide +kernel
def u127 : List ℕ := [225992340698986455744,446200062205871006400]
theorem v127 : (u127.map calcOne).sum = 1900 := by decide +kernel
def u128 : List ℕ := [298734187210084717248,301039467269344989888,151178257746291331776,371385979253175882432]
theorem v128 : (u128.map calcOne).sum = 1897 := by decide +kernel
def u129 : List ℕ := [223686506483718308544]
theorem v129 : (u129.map calcOne).sum = 2815 := by decide +kernel
def u130 : List ℕ := [373566302080460923584]
theorem v130 : (u130.map calcOne).sum = 596 := by decide +kernel
def u131 : List ℕ := [375871582139721196224]
theorem v131 : (u131.map calcOne).sum = 2072 := by decide +kernel
def u132 : List ℕ := [373602330876406141632,375907610935666414272]
theorem v132 : (u132.map calcOne).sum = 1576 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
