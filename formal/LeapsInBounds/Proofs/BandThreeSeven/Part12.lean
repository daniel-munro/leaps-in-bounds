module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u84 : List ℕ := [598529824382603506368]
theorem v84 : (u84.map calcOne).sum = 806 := by decide +kernel
def u85 : List ℕ := [233090022093315392064]
theorem v85 : (u85.map calcOne).sum = 2371 := by decide +kernel
def u86 : List ℕ := [748445648778462245376]
theorem v86 : (u86.map calcOne).sum = 2120 := by decide +kernel
def u87 : List ℕ := [226064969903777260224,593828629533109265088,523482680361792840384,525787960421053113024]
theorem v87 : (u87.map calcOne).sum = 2495 := by decide +kernel
def u88 : List ℕ := [228370812775552000704,375926750897999454912,596134472404884005568]
theorem v88 : (u88.map calcOne).sum = 2044 := by decide +kernel
def u89 : List ℕ := [522383797585948451520,448632568613152498368,450937848672412771008]
theorem v89 : (u89.map calcOne).sum = 2038 := by decide +kernel
def u90 : List ℕ := [223759135688509113024,453154200295643030208,673361921802527580864,523500712279473922752]
theorem v90 : (u90.map calcOne).sum = 1700 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
