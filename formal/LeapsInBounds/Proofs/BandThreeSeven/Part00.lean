module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u0 : List ℕ := [223685934604493824704]
theorem v0 : (u0.map calcOne).sum = 2505 := by decide +kernel
def u1 : List ℕ := [225991214663754097344,152239985690958144192,78489310872022590144]
theorem v1 : (u1.map calcOne).sum = 2429 := by decide +kernel
def u2 : List ℕ := [298697032378907140800,446252970501354595008,148835822855853482688,151141102915113755328]
theorem v2 : (u2.map calcOne).sum = 2340 := by decide +kernel
def u3 : List ℕ := [80795153743797330624,448558813373129335488]
theorem v3 : (u3.map calcOne).sum = 1368 := by decide +kernel
def u4 : List ℕ := [666408909337716368064]
theorem v4 : (u4.map calcOne).sum = 2847 := by decide +kernel
def u5 : List ℕ := [592658234518780814016,665310026561871979200,594964077390555554496,813983424877346193984]
theorem v5 : (u5.map calcOne).sum = 1965 := by decide +kernel
def u6 : List ℕ := [445084844880148337280,740232750058410639936,812884542101501805120,447390687751923077760,742538592930185380416]
theorem v6 : (u6.map calcOne).sum = 1990 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
