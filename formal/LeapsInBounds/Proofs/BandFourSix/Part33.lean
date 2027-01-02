module
public import LeapsInBounds.Proofs.BandFourSix.Work
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def u264 : List ℕ := [85450296751749897700225,94894993688692169163649,104339726091481506169729]
theorem v264 : block u264 = 2916 := by decide +kernel
def u265 : List ℕ := [10046924498796385723392]
theorem v265 : block u265 = 3560 := by decide +kernel
def u266 : List ℕ := [28936390421478873031680,38233549434628487046144,47675976557358563779584]
theorem v266 : block u266 = 1618 := by decide +kernel
def u267 : List ℕ := [66565442488699705672704,85454908420176139043712]
theorem v267 : block u267 = 2073 := by decide +kernel
def u268 : List ℕ := [94899605357118410507136]
theorem v268 : block u268 = 3011 := by decide +kernel
def u269 : List ℕ := [104344337759907747513216,104199034756090907116416,113643767158880244122496]
theorem v269 : block u269 = 1997 := by decide +kernel
def u270 : List ℕ := [94745221979484236333953,104189954382273573340033]
theorem v270 : block u270 = 2888 := by decide +kernel
def u271 : List ℕ := [113634651319215844803457,94895101775083125392256,104339834177872462398336,113784531114814733861760]
theorem v271 : block u271 = 3964 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix
