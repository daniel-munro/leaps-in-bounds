module
public import LeapsInBounds.Proofs.BandFourSix.Work
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def u312 : List ℕ := [105084403660705042564609,9896753148177157252609,19341450085119428716033,28638609098269042730497]
theorem v312 : block u312 = 3820 := by decide +kernel
def u313 : List ℕ := [38081036220999119463937,47525768623788456470017,10196511613474963514881]
theorem v313 : block u313 = 4748 := by decide +kernel
def u314 : List ℕ := [19641208550417234978305,29085940953206571984385,10196835300762467206657,19641567703551804212737]
theorem v314 : block u314 = 4104 := by decide +kernel
def u315 : List ℕ := [19641316636808191206913]
theorem v315 : block u315 = 4424 := by decide +kernel
def u316 : List ℕ := [29086049039597528212993]
theorem v316 : block u316 = 4256 := by decide +kernel
def u317 : List ℕ := [38530745976539799676417,47827904989689413690881,57270332112419490424321,76159798043760632317441]
theorem v317 : block u317 = 4880 := by decide +kernel
def u318 : List ℕ := [95049263966443119625729]
theorem v318 : block u318 = 4386 := by decide +kernel
def u319 : List ℕ := [113938729897919552996737,20091172169586377786881]
theorem v319 : block u319 = 3614 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix
