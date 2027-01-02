module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u63 : List ℕ := [226063254665639527104,76202045142585868992,296409766649470419648,443965704771917873856,228369097537414267584]
theorem v63 : (u63.map calcOne).sum = 2430 := by decide +kernel
def u64 : List ℕ := [375925035659861721792,518834393800301118144,813982298978563420800]
theorem v64 : (u64.map calcOne).sum = 2239 := by decide +kernel
def u65 : List ℕ := [445083718981365564096,517735511024456729280,812883416202719031936,447389561853140304576]
theorem v65 : (u65.map calcOne).sum = 1910 := by decide +kernel
def u66 : List ℕ := [380483839496138015424,453135631539229180608]
theorem v66 : (u66.map calcOne).sum = 2481 := by decide +kernel
def u67 : List ℕ := [673327018767909929664,675632298827170202304]
theorem v67 : (u67.map calcOne).sum = 2460 := by decide +kernel
def u68 : List ℕ := [525771089304116544192,745978810811001094848,151106771764080050880,518870431393412055744,814018336571674358400]
theorem v68 : (u68.map calcOne).sum = 2036 := by decide +kernel
def u69 : List ℕ := [448524482222095631040,450829762281355903680,600709557878098518720,153412614635854791360]
theorem v69 : (u69.map calcOne).sum = 1934 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
