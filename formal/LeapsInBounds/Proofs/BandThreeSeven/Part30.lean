module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u210 : List ℕ := [298644132332965753344,300949412392226025984]
theorem v210 : (u210.map calcOne).sum = 1827 := by decide +kernel
def u211 : List ℕ := [227198183419430072832,153447508600494518784]
theorem v211 : (u211.map calcOne).sum = 1397 := by decide +kernel
def u212 : List ℕ := [373655230107379069440,158131252210778788224]
theorem v212 : (u212.map calcOne).sum = 2423 := by decide +kernel
def u213 : List ℕ := [673486878895925641536,76149699524258718144]
theorem v213 : (u213.map calcOne).sum = 2242 := by decide +kernel
def u214 : List ℕ := [739061264331853025664,373567409982274298304,668715315160536600960,78455542396033458624]
theorem v214 : (u214.map calcOne).sum = 1531 := by decide +kernel
def u215 : List ℕ := [226011480518480912832]
theorem v215 : (u215.map calcOne).sum = 1373 := by decide +kernel
def u216 : List ℕ := [741367107203627766144]
theorem v216 : (u216.map calcOne).sum = 1351 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
