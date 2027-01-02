module
public import LeapsInBounds.Proofs.BandFourSix.Work
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def u8 : List ℕ := [10491911148060019877377,19936643550849356883457,10496522816486261220865,19941255219275598226945]
theorem v8 : block u8 = 4804 := by decide +kernel
def u9 : List ℕ := [10501206560098725471744,19945938962888062477824,37931336569376633611777,47376068972165970617857,56820765909108242081281,113489163694608304653697]
theorem v9 : block u9 = 4269 := by decide +kernel
def u10 : List ℕ := [19491508898794749126145]
theorem v10 : block u10 = 2462 := by decide +kernel
def u11 : List ℕ := [28936241301584086132225,38233400314733700146689,47675827437463776880129]
theorem v11 : block u11 = 4170 := by decide +kernel
def u12 : List ℕ := [57120524374406048343553,113788922159906110915969]
theorem v12 : block u12 = 4258 := by decide +kernel
def u13 : List ℕ := [20086344337298671363584]
theorem v13 : block u13 = 594 := by decide +kernel
def u14 : List ℕ := [29531076740088008369664,38975773677030279833088]
theorem v14 : block u14 = 2219 := by decide +kernel
def u15 : List ℕ := [114383757598410033153408,37942830318567013049857,47387527255509284513281]
theorem v15 : block u15 = 2614 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix
