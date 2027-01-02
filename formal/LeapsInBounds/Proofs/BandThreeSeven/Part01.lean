module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u7 : List ℕ := [523446651427234816704]
theorem v7 : (u7.map calcOne).sum = 3109 := by decide +kernel
def u8 : List ℕ := [525751931486495089344]
theorem v8 : (u8.map calcOne).sum = 600 := by decide +kernel
def u9 : List ℕ := [675631727083237704384]
theorem v9 : (u9.map calcOne).sum = 2987 := by decide +kernel
def u10 : List ℕ := [375890721963441431232,596098443470325981888,453118171361085006528]
theorem v10 : (u10.map calcOne).sum = 849 := by decide +kernel
def u11 : List ℕ := [673325892867969557184]
theorem v11 : (u11.map calcOne).sum = 2847 := by decide +kernel
def u12 : List ℕ := [523464683344915899072,525769963404176171712,528058355033553265344,748266076540437816000,448525071420641542848,598404867017384157888]
theorem v12 : (u12.map calcOne).sum = 2482 := by decide +kernel
def u13 : List ℕ := [600710147076644430528,152276023284069081792,81930074112752657088,154581866155843822272,80831191336908268224]
theorem v13 : (u13.map calcOne).sum = 2191 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
