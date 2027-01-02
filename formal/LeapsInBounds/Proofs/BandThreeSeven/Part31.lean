module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u217 : List ℕ := [372468527206429909440,667616432384692212096,672300175994976481536]
theorem v217 : (u217.map calcOne).sum = 2316 := by decide +kernel
def u218 : List ℕ := [598548947022180528384,600854227081440801024,303237804021603119616,523445525528487670272]
theorem v218 : (u218.map calcOne).sum = 2085 := by decide +kernel
def u219 : List ℕ := [373584316005434012160,375889596064694284800,598547266971651285312]
theorem v219 : (u219.map calcOne).sum = 1826 := by decide +kernel
def u220 : List ℕ := [223740549478440768000,371296487600888222208,155699880366384615936,303255818488832070144,523463539995716620800]
theorem v220 : (u220.map calcOne).sum = 2533 := by decide +kernel
def u221 : List ℕ := [373602330472662962688,375907610531923235328,302156381559127282176,228405706740191728128]
theorem v221 : (u221.map calcOne).sum = 2175 := by decide +kernel
def u222 : List ℕ := [448613428247076278784,598529252642935017792]
theorem v222 : (u222.map calcOne).sum = 1570 := by decide +kernel
def u223 : List ℕ := [298698747618138001536]
theorem v223 : (u223.map calcOne).sum = 1945 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
