module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u252 : List ℕ := [528238499292435976320]
theorem v252 : (u252.map calcOne).sum = 816 := by decide +kernel
def u253 : List ℕ := [748446220799320526976]
theorem v253 : (u253.map calcOne).sum = 1934 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
