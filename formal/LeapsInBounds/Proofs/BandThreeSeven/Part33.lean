module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u231 : List ℕ := [598476898503374934144,600782178562635206784,595071618701895405696,527030949589839253632]
theorem v231 : (u231.map calcOne).sum = 2366 := by decide +kernel
def u232 : List ℕ := [225992912584552751424]
theorem v232 : (u232.map calcOne).sum = 2067 := by decide +kernel
def u233 : List ℕ := [448650583491509751936,450955863550770024576]
theorem v233 : (u233.map calcOne).sum = 2512 := by decide +kernel
def u234 : List ℕ := [301094654027716366464,521302375534600917120]
theorem v234 : (u234.map calcOne).sum = 208 := by decide +kernel
def u235 : List ℕ := [223687078369284604224]
theorem v235 : (u235.map calcOne).sum = 2815 := by decide +kernel
def u236 : List ℕ := [518834983547546906880,523518727157831176320,525824007217091448960]
theorem v236 : (u236.map calcOne).sum = 1621 := by decide +kernel
def u237 : List ℕ := [452072778244295495808]
theorem v237 : (u237.map calcOne).sum = 1018 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
