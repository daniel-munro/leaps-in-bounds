module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u14 : List ℕ := [85514934947192537664,223740549477347664576]
theorem v14 : (u14.map calcOne).sum = 2438 := by decide +kernel
def u15 : List ℕ := [371296487599795118784,155699880365291512512,303255818487738966720,523463539994623517376,818611445172885820032]
theorem v15 : (u15.map calcOne).sum = 2039 := by decide +kernel
def u16 : List ℕ := [373602330471569859264]
theorem v16 : (u16.map calcOne).sum = 2989 := by decide +kernel
def u17 : List ℕ := [375907610530830131904,302156381558034178752,228405706739098624704]
theorem v17 : (u17.map calcOne).sum = 2162 := by decide +kernel
def u18 : List ℕ := [448613428245983175360]
theorem v18 : (u18.map calcOne).sum = 913 := by decide +kernel
def u19 : List ℕ := [233089450349382894144]
theorem v19 : (u19.map calcOne).sum = 2008 := by decide +kernel
def u20 : List ℕ := [748445077034529747456]
theorem v20 : (u20.map calcOne).sum = 2273 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
