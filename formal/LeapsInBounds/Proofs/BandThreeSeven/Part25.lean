module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u175 : List ℕ := [372467428098562597440,304426758986506445376]
theorem v175 : (u175.map calcOne).sum = 1301 := by decide +kernel
def u176 : List ℕ := [148836403529024029248,298716199125766644288]
theorem v176 : (u176.map calcOne).sum = 1789 := by decide +kernel
def u177 : List ℕ := [301021479185026916928,230675530013710492224]
theorem v177 : (u177.map calcOne).sum = 2155 := by decide +kernel
def u178 : List ℕ := [598439189643042497088,303327322056801657408,450883260179249111616,229576647237866103360]
theorem v178 : (u178.map calcOne).sum = 2288 := by decide +kernel
def u179 : List ℕ := [597340306867198108224,84344566455462539712,747256131263056847232]
theorem v179 : (u179.map calcOne).sum = 2123 := by decide +kernel
def u180 : List ℕ := [228405161785094324544,158059212613777899840]
theorem v180 : (u180.map calcOne).sum = 2059 := by decide +kernel
def u181 : List ℕ := [230711004656869065024,156960329837933510976,447425626238259830976,379384957126203678912]
theorem v181 : (u181.map calcOne).sum = 2055 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
