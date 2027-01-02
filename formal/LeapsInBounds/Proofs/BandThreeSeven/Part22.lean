module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u154 : List ℕ := [676947345860658467136,76148573622237954624]
theorem v154 : (u154.map calcOne).sum = 2458 := by decide +kernel
def u155 : List ℕ := [443912233251569959488,739060138429832262144,373566284080253534784,375871564139513807424,525751359736256422464]
theorem v155 : (u155.map calcOne).sum = 2443 := by decide +kernel
def u156 : List ℕ := [78454416494012695104,226010354616460149312]
theorem v156 : (u156.map calcOne).sum = 1949 := by decide +kernel
def u157 : List ℕ := [446218076123344699968,741365981301607002624]
theorem v157 : (u157.map calcOne).sum = 1860 := by decide +kernel
def u158 : List ℕ := [372467401304409145920,298716172331613192768]
theorem v158 : (u158.map calcOne).sum = 2335 := by decide +kernel
def u159 : List ℕ := [301021452390873465408]
theorem v159 : (u159.map calcOne).sum = 986 := by decide +kernel
def u160 : List ℕ := [298752201127558410816,301057481186818683456]
theorem v160 : (u160.map calcOne).sum = 2092 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
