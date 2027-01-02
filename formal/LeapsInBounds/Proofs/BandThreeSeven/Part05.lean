module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u35 : List ℕ := [452072751449048916672,520149449357050286784]
theorem v35 : (u35.map calcOne).sum = 1023 := by decide +kernel
def u36 : List ℕ := [601988575841736749760]
theorem v36 : (u36.map calcOne).sum = 2273 := by decide +kernel
def u37 : List ℕ := [373692385350719414976,375997665409979687616,226136455886926029504,446344177393810580160]
theorem v37 : (u37.map calcOne).sum = 2030 := by decide +kernel
def u38 : List ℕ := [675739242000944497344,448560529017040839360]
theorem v38 : (u38.map calcOne).sum = 2384 := by decide +kernel
def u39 : List ℕ := [450865809076301112000,377114580103505158848,303363905284569604800]
theorem v39 : (u39.map calcOne).sum = 1697 := by decide +kernel
def u40 : List ℕ := [523571626791454155456,671127564913901609664,373710417268400497344]
theorem v40 : (u40.map calcOne).sum = 2164 := by decide +kernel
def u41 : List ℕ := [376015697327660769984,305669748156344345280]
theorem v41 : (u41.map calcOne).sum = 1420 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
