module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u245 : List ℕ := [78599095181730128064]
theorem v245 : (u245.map calcOne).sum = 2312 := by decide +kernel
def u246 : List ℕ := [593954721866876981376,595072736076324671616,742628674198772125824]
theorem v246 : (u246.map calcOne).sum = 2498 := by decide +kernel
def u247 : List ℕ := [815280466241863291008,741529237269067337856,452108815837406433408,86614961487827706048]
theorem v247 : (u247.map calcOne).sum = 2506 := by decide +kernel
def u248 : List ℕ := [381762866666090008704,454414658709181173888]
theorem v248 : (u248.map calcOne).sum = 1156 := by decide +kernel
def u249 : List ℕ := [85516078711983317184,380663983890245619840]
theorem v249 : (u249.map calcOne).sum = 2014 := by decide +kernel
def u250 : List ℕ := [523573342030685016192,671129280153132470400,455532672918628864128,603088611041076318336,823296332547960868992]
theorem v250 : (u250.map calcOne).sum = 2323 := by decide +kernel
def u251 : List ℕ := [673435123024907210880,675740403084167483520,601989174111371530368]
theorem v251 : (u251.map calcOne).sum = 2232 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
