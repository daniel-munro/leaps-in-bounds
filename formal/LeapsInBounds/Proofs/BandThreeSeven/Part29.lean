module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u203 : List ℕ := [452107689935385669888,86613835585806942528,159265627628898107712,454413532807160410368]
theorem v203 : (u203.map calcOne).sum = 1833 := by decide +kernel
def u204 : List ℕ := [85514952809962553664]
theorem v204 : (u204.map calcOne).sum = 1838 := by decide +kernel
def u205 : List ℕ := [450939564314179412160,818703223943511417024,748357274772194992320,750662554831455264960,453245407185954152640]
theorem v205 : (u205.map calcOne).sum = 2102 := by decide +kernel
def u206 : List ℕ := [600801345308401606848,821009066815286157504]
theorem v206 : (u206.map calcOne).sum = 1567 := by decide +kernel
def u207 : List ℕ := [747258391996350603456,673507163023554650304]
theorem v207 : (u207.map calcOne).sum = 1701 := by decide +kernel
def u208 : List ℕ := [675812443082814922944,148782351338743558656]
theorem v208 : (u208.map calcOne).sum = 2264 := by decide +kernel
def u209 : List ℕ := [296338289461191012864,80741682226687406592,228297620349134860800,448505341856019411456,743653247034281714112]
theorem v209 : (u209.map calcOne).sum = 1872 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
