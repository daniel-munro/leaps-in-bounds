module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u182 : List ℕ := [373674397265463877824,375979677324724150464,305633728153407725760,673397387782739730624]
theorem v182 : (u182.map calcOne).sum = 2410 := by decide +kernel
def u183 : List ℕ := [378285520196498890944,525841458318946345152,304534845377563336896,672298505006895341760]
theorem v183 : (u183.map calcOne).sum = 2330 := by decide +kernel
def u184 : List ℕ := [223685952467263840704]
theorem v184 : (u184.map calcOne).sum = 3162 := by decide +kernel
def u185 : List ℕ := [225991232526524113344]
theorem v185 : (u185.map calcOne).sum = 538 := by decide +kernel
def u186 : List ℕ := [375871028123266728384]
theorem v186 : (u186.map calcOne).sum = 2371 := by decide +kernel
def u187 : List ℕ := [152240003553728160192]
theorem v187 : (u187.map calcOne).sum = 842 := by decide +kernel
def u188 : List ℕ := [302155827946415993280,156923747164012429632]
theorem v188 : (u188.map calcOne).sum = 2448 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
