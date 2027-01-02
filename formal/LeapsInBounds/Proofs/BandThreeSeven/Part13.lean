module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u91 : List ℕ := [525805992338734195392]
theorem v91 : (u91.map calcOne).sum = 1345 := by decide +kernel
def u92 : List ℕ := [297509801847716860608,379348928332403323584,447425626240404693696]
theorem v92 : (u92.map calcOne).sum = 2395 := by decide +kernel
def u93 : List ℕ := [379384957128348541632,223794601670866125504,373674397267608740544]
theorem v93 : (u93.map calcOne).sum = 2214 := by decide +kernel
def u94 : List ℕ := [375979677326869013184,305633728155552588480]
theorem v94 : (u94.map calcOne).sum = 2506 := by decide +kernel
def u95 : List ℕ := [673397387784884593344,378285520198643753664,525841458321091207872]
theorem v95 : (u95.map calcOne).sum = 2316 := by decide +kernel
def u96 : List ℕ := [304534845379708199616,672298505009040204480,159302764597304635968]
theorem v96 : (u96.map calcOne).sum = 1599 := by decide +kernel
def u97 : List ℕ := [822214329404898943488,304498262705787118272]
theorem v97 : (u97.map calcOne).sum = 1286 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
