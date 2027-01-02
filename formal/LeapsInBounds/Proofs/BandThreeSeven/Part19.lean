module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u133 : List ℕ := [302156381962870461120]
theorem v133 : (u133.map calcOne).sum = 2422 := by decide +kernel
def u134 : List ℕ := [228405707143934907072,448613428650819457728,596169366773266911936,148872423531023184576,298752219127765799616]
theorem v134 : (u134.map calcOne).sum = 2439 := by decide +kernel
def u135 : List ℕ := [301057499187026072256,230711550015709647552,598475209645041652416]
theorem v135 : (u135.map calcOne).sum = 2190 := by decide +kernel
def u136 : List ℕ := [232909324229239644864]
theorem v136 : (u136.map calcOne).sum = 2312 := by decide +kernel
def u137 : List ℕ := [159194124052388909760,231845916095480074944]
theorem v137 : (u137.map calcOne).sum = 2394 := by decide +kernel
def u138 : List ℕ := [673327018903201915584,675632298962462188224]
theorem v138 : (u138.map calcOne).sum = 2166 := by decide +kernel
def u139 : List ℕ := [673363047699147133632,675668327758407406272,525807118235353748160,746014839742238298816,302192419555981398720,231846470384664974016]
theorem v139 : (u139.map calcOne).sum = 2366 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
