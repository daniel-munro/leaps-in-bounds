module
public import LeapsInBounds.Proofs.BandFourSix.Work
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def u0 : List ℕ := [9746945410163715171841,19044104423313329186305]
theorem v0 : block u0 = 3552 := by decide +kernel
def u1 : List ℕ := [28486531546043405919745,37931228482985677383169]
theorem v1 : block u1 = 3618 := by decide +kernel
def u2 : List ℕ := [47375960885775014389249]
theorem v2 : block u2 = 2992 := by decide +kernel
def u3 : List ℕ := [10641539313965443671553,20086236250907715134977]
theorem v3 : block u3 = 4530 := by decide +kernel
def u4 : List ℕ := [29530968653697052141057,10646150982391685015040,20090847919333956478464]
theorem v4 : block u4 = 2578 := by decide +kernel
def u5 : List ℕ := [29535580322123293484544,9756239713890338956801,19053398727039952971265,28498131129829289977345]
theorem v5 : block u5 = 2286 := by decide +kernel
def u6 : List ℕ := [10346498932499891185153]
theorem v6 : block u6 = 6112 := by decide +kernel
def u7 : List ℕ := [19791231335289228191233,10786914938326174754304,20231647341115511760384]
theorem v7 : block u7 = 2105 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix
