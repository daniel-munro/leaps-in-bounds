module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u28 : List ℕ := [742574630523296318016,747258374133580587456,673507145160784634304]
theorem v28 : (u28.map calcOne).sum = 2027 := by decide +kernel
def u29 : List ℕ := [675812425220044906944]
theorem v29 : (u29.map calcOne).sum = 1855 := by decide +kernel
def u30 : List ℕ := [227199872680413405888,594963532309745410752,373656919368362402496]
theorem v30 : (u30.map calcOne).sum = 2129 := by decide +kernel
def u31 : List ℕ := [521212857490809856704,226100989904569017024,593864649533901021888]
theorem v31 : (u31.map calcOne).sum = 1956 := by decide +kernel
def u32 : List ℕ := [523518700362584597184]
theorem v32 : (u32.map calcOne).sum = 2989 := by decide +kernel
def u33 : List ℕ := [525823980421844869824]
theorem v33 : (u33.map calcOne).sum = 683 := by decide +kernel
def u34 : List ℕ := [675703776018587484864,520113420561105068736]
theorem v34 : (u34.map calcOne).sum = 2241 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
