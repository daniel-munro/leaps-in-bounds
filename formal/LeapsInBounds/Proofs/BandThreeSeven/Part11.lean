module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u77 : List ℕ := [448650582941868765888,450955863001129038528,223741121221280162496]
theorem v77 : (u77.map calcOne).sum = 2017 := by decide +kernel
def u78 : List ℕ := [371297059343727616704,453136185828414079680,673343907335298630336]
theorem v78 : (u78.map calcOne).sum = 1150 := by decide +kernel
def u79 : List ℕ := [373602902215502357184]
theorem v79 : (u79.map calcOne).sum = 3162 := by decide +kernel
def u80 : List ℕ := [523482697812244972224]
theorem v80 : (u80.map calcOne).sum = 552 := by decide +kernel
def u81 : List ℕ := [525787977871505244864]
theorem v81 : (u81.map calcOne).sum = 2656 := by decide +kernel
def u82 : List ℕ := [523518726608190190272,525824006667450462912]
theorem v82 : (u82.map calcOne).sum = 1355 := by decide +kernel
def u83 : List ℕ := [452072777694654509760,378322102875718955712]
theorem v83 : (u83.map calcOne).sum = 2507 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
