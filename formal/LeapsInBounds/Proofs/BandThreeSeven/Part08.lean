module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u56 : List ℕ := [298645276507888710144,593793181686151012800]
theorem v56 : (u56.map calcOne).sum = 1626 := by decide +kernel
def u57 : List ℕ := [598476925296435282240,600782205355695554880]
theorem v57 : (u57.map calcOne).sum = 1741 := by decide +kernel
def u58 : List ℕ := [527030976382899601728,158132396385701745024]
theorem v58 : (u58.map calcOne).sum = 1985 := by decide +kernel
def u59 : List ℕ := [453280301563964047680,673488023070848598336]
theorem v59 : (u59.map calcOne).sum = 2118 := by decide +kernel
def u60 : List ℕ := [821043961193296052544,523626813547794940224,525932093607055212864,160438239257476485504,455586144435738788160]
theorem v60 : (u60.map calcOne).sum = 2253 := by decide +kernel
def u61 : List ℕ := [823349804065070793024,151052156891226211008]
theorem v61 : (u61.map calcOne).sum = 2518 := by decide +kernel
def u62 : List ℕ := [371259878398110761664,297509203579175207616,223757974606379254464]
theorem v62 : (u62.map calcOne).sum = 1827 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
