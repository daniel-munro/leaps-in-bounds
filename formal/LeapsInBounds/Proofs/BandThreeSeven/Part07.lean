module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u49 : List ℕ := [373728431735629447872,376033711794889720512,373602902764050215616,523482698360792830656]
theorem v49 : (u49.map calcOne).sum = 2320 := by decide +kernel
def u50 : List ℕ := [525787978420053103296,523518727156738048704]
theorem v50 : (u50.map calcOne).sum = 2323 := by decide +kernel
def u51 : List ℕ := [525824007215998321344,452072778243202368192,378322103424266814144]
theorem v51 : (u51.map calcOne).sum = 2210 := by decide +kernel
def u52 : List ℕ := [598529824931151364800,746085763053598819008,298788819811355091648,448668615408097706688]
theorem v52 : (u52.map calcOne).sum = 2010 := by decide +kernel
def u53 : List ℕ := [450973895467357979328,380627946296041554624]
theorem v53 : (u53.map calcOne).sum = 1240 := by decide +kernel
def u54 : List ℕ := [748391605925373559488,446218666146521186880]
theorem v54 : (u54.map calcOne).sum = 1524 := by decide +kernel
def u55 : List ℕ := [379456460843269775808,305705786024334221760,378357578067425386944,308011628896108962240]
theorem v55 : (u55.map calcOne).sum = 2223 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
