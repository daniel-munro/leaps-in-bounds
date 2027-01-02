module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u112 : List ℕ := [450993035834527326528,671200757341411877184,818756695463859331392,603160088229355725120]
theorem v112 : (u112.map calcOne).sum = 1615 := by decide +kernel
def u113 : List ℕ := [750716026351803179328,77283476400081498816]
theorem v113 : (u113.map calcOne).sum = 2404 := by decide +kernel
def u114 : List ℕ := [445047136029413503680,223740523088030495424,371296461210477949632,76184593624237109952]
theorem v114 : (u114.map calcOne).sum = 2170 := by decide +kernel
def u115 : List ℕ := [443948253253569114816,373602304082252690112,375907584141512962752]
theorem v115 : (u115.map calcOne).sum = 2529 := by decide +kernel
def u116 : List ℕ := [525787379738255577792,370197024280773161664,302156355168717009600,370233053076718379712]
theorem v116 : (u116.map calcOne).sum = 2512 := by decide +kernel
def u117 : List ℕ := [452072179561404842688,306696581725250400960,379348373768341566144,305633173591490831040]
theorem v117 : (u117.map calcOne).sum = 1639 := by decide +kernel
def u118 : List ℕ := [152241674539778708160,520005334169110713024]
theorem v118 : (u118.map calcOne).sum = 2417 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
