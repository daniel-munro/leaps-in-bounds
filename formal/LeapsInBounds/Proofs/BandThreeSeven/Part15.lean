module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u105 : List ℕ := [158131270486918971840]
theorem v105 : (u105.map calcOne).sum = 1786 := by decide +kernel
def u106 : List ℕ := [673486897172065825152,821042835294513279360,230783062530010137024,525930967708272439680]
theorem v106 : (u106.map calcOne).sum = 2470 := by decide +kernel
def u107 : List ℕ := [160437113358693712320,823348678166288019840]
theorem v107 : (u107.map calcOne).sum = 1601 := by decide +kernel
def u108 : List ℕ := [226011498794621096448]
theorem v108 : (u108.map calcOne).sum = 1449 := by decide +kernel
def u109 : List ℕ := [741367125479767949760,375891294391363711488,375927323187308929536]
theorem v109 : (u109.map calcOne).sum = 2451 := by decide +kernel
def u110 : List ℕ := [525843147583167668544,746050869090052219200,672300194271116665152]
theorem v110 : (u110.map calcOne).sum = 2322 := by decide +kernel
def u111 : List ℕ := [598548965298320712000,600854245357580984640,155845130656265023872]
theorem v111 : (u111.map calcOne).sum = 2326 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
