module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u70 : List ℕ := [300968552758302245568]
theorem v70 : (u70.map calcOne).sum = 1842 := by decide +kernel
def u71 : List ℕ := [521176274265186796224,816324179443449098880]
theorem v71 : (u71.map calcOne).sum = 2414 := by decide +kernel
def u72 : List ℕ := [447425599446251242176,373674370473455289024]
theorem v72 : (u72.map calcOne).sum = 1949 := by decide +kernel
def u73 : List ℕ := [375979650532715561664,373710399269400507072]
theorem v73 : (u73.map calcOne).sum = 2451 := by decide +kernel
def u74 : List ℕ := [376015679328660779712,525895474925403394752,380663394142999831104]
theorem v74 : (u74.map calcOne).sum = 2156 := by decide +kernel
def u75 : List ℕ := [675811299321262133760,523464665894563889856,525769945953824162496]
theorem v75 : (u75.map calcOne).sum = 2386 := by decide +kernel
def u76 : List ℕ := [375908736430770504384,596116457937655055040]
theorem v76 : (u76.map calcOne).sum = 2153 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
