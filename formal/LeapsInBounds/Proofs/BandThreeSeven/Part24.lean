module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u168 : List ℕ := [377114579552812413504,303363904733876859456]
theorem v168 : (u168.map calcOne).sum = 1756 := by decide +kernel
def u169 : List ℕ := [523571626240761410112,158131823951473295808]
theorem v169 : (u169.map calcOne).sum = 2310 := by decide +kernel
def u170 : List ℕ := [673487450636620149120,297509229958865388096,229468560846809236032]
theorem v170 : (u170.map calcOne).sum = 2346 := by decide +kernel
def u171 : List ℕ := [223758000986069434944,226063281045329707584,155717331874013282880,523480991503345287744]
theorem v171 : (u171.map calcOne).sum = 2525 := by decide +kernel
def u172 : List ℕ := [228369123917104448064,375925062039551902272,154618449098168894016]
theorem v172 : (u172.map calcOne).sum = 1531 := by decide +kernel
def u173 : List ℕ := [522382108727500898880]
theorem v173 : (u173.map calcOne).sum = 1317 := by decide +kernel
def u174 : List ℕ := [222551603705874764352,304390730190561227328]
theorem v174 : (u174.map calcOne).sum = 1546 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
