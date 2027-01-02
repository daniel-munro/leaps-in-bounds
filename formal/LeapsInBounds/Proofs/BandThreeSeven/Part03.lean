module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u21 : List ℕ := [666444946930827305664,596098997759510880960]
theorem v21 : (u21.map calcOne).sum = 703 := by decide +kernel
def u22 : List ℕ := [668750789802602046144]
theorem v22 : (u22.map calcOne).sum = 3109 := by decide +kernel
def u23 : List ℕ := [595000114983666492096]
theorem v23 : (u23.map calcOne).sum = 147 := by decide +kernel
def u24 : List ℕ := [528237909680415081024]
theorem v24 : (u24.map calcOne).sum = 2987 := by decide +kernel
def u25 : List ℕ := [151107897662862824064,814019462470457131584,448525608120878404224,743673513299140706880,153413740534637564544]
theorem v25 : (u25.map calcOne).sum = 2240 := by decide +kernel
def u26 : List ℕ := [300969678657085018752]
theorem v26 : (u26.map calcOne).sum = 1634 := by decide +kernel
def u27 : List ℕ := [816325305342231872064,447426725345034015360]
theorem v27 : (u27.map calcOne).sum = 2429 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
