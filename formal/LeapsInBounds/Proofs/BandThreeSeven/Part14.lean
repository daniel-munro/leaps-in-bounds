module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u98 : List ℕ := [230747587886851564224,303399379929942729408,233053430758626304704]
theorem v98 : (u98.map calcOne).sum = 2163 := by decide +kernel
def u99 : List ℕ := [450884949443470435008,671092670950354985664,597341996131419431616,523590767158623478464]
theorem v99 : (u99.map calcOne).sum = 2274 := by decide +kernel
def u100 : List ℕ := [525896047217883751104,376034837694830092992,596242559201714643648,743798497324162097856]
theorem v100 : (u100.map calcOne).sum = 2186 := by decide +kernel
def u101 : List ℕ := [528201890089658491584,675757828212105945792]
theorem v101 : (u101.map calcOne).sum = 1728 := by decide +kernel
def u102 : List ℕ := [298644150609105936960,300949430668366209600]
theorem v102 : (u102.map calcOne).sum = 2406 := by decide +kernel
def u103 : List ℕ := [450829226265108824640,227198201695570256448]
theorem v103 : (u103.map calcOne).sum = 2429 := by decide +kernel
def u104 : List ℕ := [377114026088258089536,231881945305854525888,527029850484116828544]
theorem v104 : (u104.map calcOne).sum = 2542 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
