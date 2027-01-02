module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u189 : List ℕ := [452071652342274732288]
theorem v189 : (u189.map calcOne).sum = 806 := by decide +kernel
def u190 : List ℕ := [83173072345076875584]
theorem v190 : (u190.map calcOne).sum = 2656 := by decide +kernel
def u191 : List ℕ := [598528699030223728896]
theorem v191 : (u191.map calcOne).sum = 2203 := by decide +kernel
def u192 : List ℕ := [746084637152671183104,155824864388168040768,450972769566430343424,85478915216851616064,748390480024445923584]
theorem v192 : (u192.map calcOne).sum = 2495 := by decide +kernel
def u193 : List ℕ := [151053300652779000192]
theorem v193 : (u193.map calcOne).sum = 1431 := by decide +kernel
def u194 : List ℕ := [666408927337925853504,300933096249521615232]
theorem v194 : (u194.map calcOne).sum = 1812 := by decide +kernel
def u195 : List ℕ := [300969125045466833280,450884949441325572288]
theorem v195 : (u195.map calcOne).sum = 2053 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
