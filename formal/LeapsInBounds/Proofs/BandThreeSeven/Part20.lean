module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u140 : List ℕ := [304498262427756139200,230747587608820585152]
theorem v140 : (u140.map calcOne).sum = 2341 := by decide +kernel
def u141 : List ℕ := [85515506826417021504]
theorem v141 : (u141.map calcOne).sum = 2067 := by decide +kernel
def u142 : List ℕ := [373656945749259981504,521212883871707435712,305616276637203829440,453172214759651283648,673379936266535834304]
theorem v142 : (u142.map calcOne).sum = 1783 := by decide +kernel
def u143 : List ℕ := [523518726743482176192,525824006802742448832]
theorem v143 : (u143.map calcOne).sum = 1617 := by decide +kernel
def u144 : List ℕ := [452072777829946495680,378322103011010941632,598529824517895492288]
theorem v144 : (u144.map calcOne).sum = 2397 := by decide +kernel
def u145 : List ℕ := [748445648913754231296,230711004934899503808,156960330115963949760,229612122159055114944]
theorem v145 : (u145.map calcOne).sum = 2137 := by decide +kernel
def u146 : List ℕ := [159266172987738690240]
theorem v146 : (u146.map calcOne).sum = 2584 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
