module
public import LeapsInBounds.Proofs.BandFourSix.Work
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def u144 : List ℕ := [85449970804008122107393,10046635142799435032065,19491332079741706495489,57120384138303884551681]
theorem v144 : block u144 = 4292 := by decide +kernel
def u145 : List ℕ := [76009850069645026444801,85454582472434363450881,10196514938398324090369,19641211875340595553793]
theorem v145 : block u145 = 4920 := by decide +kernel
def u146 : List ℕ := [38530677798023082862081,47827836811172696876545,57270263933902773609985]
theorem v146 : block u146 = 2812 := by decide +kernel
def u147 : List ℕ := [76159729865243915503105]
theorem v147 : block u147 = 4638 := by decide +kernel
def u148 : List ℕ := [85604462268033252509185]
theorem v148 : block u148 = 1390 := by decide +kernel
def u149 : List ℕ := [9756315096145744406017]
theorem v149 : block u149 = 6638 := by decide +kernel
def u150 : List ℕ := [19053474109295358420481,37942940031977845728769,56832405963318987621889]
theorem v150 : block u150 = 2356 := by decide +kernel
def u151 : List ℕ := [66274833086049064355329,75719530022991335818753]
theorem v151 : block u151 = 5108 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix
