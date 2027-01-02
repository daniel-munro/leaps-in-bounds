module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u161 : List ℕ := [450937276783561298496,305705196001157734848]
theorem v161 : (u161.map calcOne).sum = 2227 := by decide +kernel
def u162 : List ℕ := [600853101179420037504,303237804014103724608,523445525520988275264,373584315997934617152]
theorem v162 : (u162.map calcOne).sum = 2091 := by decide +kernel
def u163 : List ℕ := [375889596057194889792,228423721061408600640]
theorem v163 : (u163.map calcOne).sum = 1536 := by decide +kernel
def u164 : List ℕ := [448631442568293151296,148782923079438066240,296338861201885520448]
theorem v164 : (u164.map calcOne).sum = 2532 := by decide +kernel
def u165 : List ℕ := [378177987686571983424,598385709193456534080,298644704073660260928]
theorem v165 : (u165.map calcOne).sum = 2484 := by decide +kernel
def u166 : List ℕ := [448524499670402875968,450829779729663148608]
theorem v166 : (u166.map calcOne).sum = 2280 := by decide +kernel
def u167 : List ℕ := [448560528466348094016,450865808525608366656]
theorem v167 : (u167.map calcOne).sum = 1571 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
