module
public import LeapsInBounds.Proofs.BandFourSix.Work
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def u256 : List ℕ := [67010432471560486421760]
theorem v256 : block u256 = 3408 := by decide +kernel
def u257 : List ℕ := [76455164874349823427840,85899861811292094891264,104789327742768528262272]
theorem v257 : block u257 = 2648 := by decide +kernel
def u258 : List ℕ := [75864906227621575574401,85309638630410912580481,94754335567353184043905,76305322233447859143552,85750054636237196149632,95194751573179467613056]
theorem v258 : block u258 = 3258 := by decide +kernel
def u259 : List ℕ := [9892433034771255321601]
theorem v259 : block u259 = 5280 := by decide +kernel
def u260 : List ℕ := [19334860157501332055041,28632019170650946069505,47521485093333433377793]
theorem v260 : block u260 = 3482 := by decide +kernel
def u261 : List ℕ := [66410951024674575270913,85300416956151008641921]
theorem v261 : block u261 = 3088 := by decide +kernel
def u262 : List ℕ := [94745113893093280105345]
theorem v262 : block u262 = 4836 := by decide +kernel
def u263 : List ℕ := [104189846295882617111425,10042312830370144379905,47671364888932322436097,66560830820273464329217]
theorem v263 : block u263 = 4906 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix
