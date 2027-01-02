module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u42 : List ℕ := [673433407785676350144]
theorem v42 : (u42.map calcOne).sum = 2505 := by decide +kernel
def u43 : List ℕ := [300968553306850104000,521176274813734654656]
theorem v43 : (u43.map calcOne).sum = 1030 := by decide +kernel
def u44 : List ℕ := [447425599994799100608,373674371022003147456]
theorem v44 : (u44.map calcOne).sum = 2051 := by decide +kernel
def u45 : List ℕ := [375979651081263420096,373710399817948365504]
theorem v45 : (u45.map calcOne).sum = 2486 := by decide +kernel
def u46 : List ℕ := [376015679877208638144,525895475473951253184]
theorem v46 : (u46.map calcOne).sum = 2334 := by decide +kernel
def u47 : List ℕ := [226154470354154980032,446362191861039530688,528201318345725993664,675757256468173447872]
theorem v47 : (u47.map calcOne).sum = 2284 := by decide +kernel
def u48 : List ℕ := [448542514688324571840,450847794747584844480,303381919751798555328,523589641258683105984]
theorem v48 : (u48.map calcOne).sum = 2493 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
