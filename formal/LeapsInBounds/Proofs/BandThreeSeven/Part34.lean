module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u238 : List ℕ := [83174198247097639104]
theorem v238 : (u238.map calcOne).sum = 2072 := by decide +kernel
def u239 : List ℕ := [378322103425359941760]
theorem v239 : (u239.map calcOne).sum = 888 := by decide +kernel
def u240 : List ℕ := [598529824932244492416]
theorem v240 : (u240.map calcOne).sum = 2422 := by decide +kernel
def u241 : List ℕ := [746085763054691946624,448668615409190834304,450973895468451106944,85480041118872379584,380627946297134682240]
theorem v241 : (u241.map calcOne).sum = 2322 := by decide +kernel
def u242 : List ℕ := [748391605926466687104,80885235012384076032,596240861697530929344,153537027055475241216,228459750552013901952,448667472058898452608]
theorem v242 : (u242.map calcOne).sum = 1773 := by decide +kernel
def u243 : List ℕ := [298806262535844794496]
theorem v243 : (u243.map calcOne).sum = 2584 := by decide +kernel
def u244 : List ℕ := [301111542595105067136,521302929823785816192]
theorem v244 : (u244.map calcOne).sum = 427 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
