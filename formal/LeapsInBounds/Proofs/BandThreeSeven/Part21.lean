module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u147 : List ℕ := [377116268952325722816,744879928581657727680,523573315640274719424,671129253762722173632]
theorem v147 : (u147.map calcOne).sum = 2282 := by decide +kernel
def u148 : List ℕ := [376017386176481333952,743781045805813338816,673435096634496914112]
theorem v148 : (u148.map calcOne).sum = 1947 := by decide +kernel
def u149 : List ℕ := [675740376693757186752,670029816833017385664]
theorem v149 : (u149.map calcOne).sum = 1159 := by decide +kernel
def u150 : List ℕ := [601989147720961233600,303326768317370475072,158094687534966911424]
theorem v150 : (u150.map calcOne).sum = 2238 := by decide +kernel
def u151 : List ℕ := [84344012716031357376,156995804759122522560,86649855587806097856,302158642696164217344]
theorem v151 : (u151.map calcOne).sum = 2473 := by decide +kernel
def u152 : List ℕ := [452074467092022956352,819838126721354961216,598531513779971952960,746087451902419407168]
theorem v152 : (u152.map calcOne).sum = 2322 := by decide +kernel
def u153 : List ℕ := [450975584316178567488,818739243945510572352,748393294774194147648,750698574833454420288,744988014972714619200]
theorem v153 : (u153.map calcOne).sum = 2057 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
