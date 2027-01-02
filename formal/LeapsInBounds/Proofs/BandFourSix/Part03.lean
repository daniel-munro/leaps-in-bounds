module
public import LeapsInBounds.Proofs.BandFourSix.Work
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def u24 : List ℕ := [57720192130910912079361,67017351144060526093825,76459778266790602827265]
theorem v24 : block u24 = 3328 := by decide +kernel
def u25 : List ℕ := [85904475203732874290689]
theorem v25 : block u25 = 2308 := by decide +kernel
def u26 : List ℕ := [95349207606522211296769,29086054097194249176577]
theorem v26 : block u26 = 5074 := by decide +kernel
def u27 : List ℕ := [38530751034136520640001,47827910047286134654465,57270337170016211387905]
theorem v27 : block u27 = 3562 := by decide +kernel
def u28 : List ℕ := [95049269024039840589313]
theorem v28 : block u28 = 4592 := by decide +kernel
def u29 : List ℕ := [104494001426829177595393,29526470103020532745729,38971167039962804209153,48413594162692880942593]
theorem v29 : block u29 = 3662 := by decide +kernel
def u30 : List ℕ := [95489685029866124158465,104934417432655461164545,29821618008199885039104]
theorem v30 : block u30 = 3475 := by decide +kernel
def u31 : List ℕ := [39266314945142156502528,48708742067872233235968,86487673921895862437376]
theorem v31 : block u31 = 1605 := by decide +kernel
end LeapsInBounds.Proofs.BandFourSix
