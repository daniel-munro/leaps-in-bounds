module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u119 : List ℕ := [298698721227727704768,446254659350175158976,151142791763934319296,518906451393266324160]
theorem v119 : (u119.map calcOne).sum = 2244 := by decide +kernel
def u120 : List ℕ := [448560502221949899456,450865782281210172096,445155222420470371008]
theorem v120 : (u120.map calcOne).sum = 1823 := by decide +kernel
def u121 : List ℕ := [377114553308414218944,159158658070031897280]
theorem v121 : (u121.map calcOne).sum = 2289 := by decide +kernel
def u122 : List ℕ := [306714596192479351488,379366388235570516672,305615159262774563520,151052157026518196928,371259878533402747584]
theorem v122 : (u122.map calcOne).sum = 2203 := by decide +kernel
def u123 : List ℕ := [297509203714467193536,223757974741671240384]
theorem v123 : (u123.map calcOne).sum = 1826 := by decide +kernel
def u124 : List ℕ := [226063254800931513024,223794003537616458432]
theorem v124 : (u124.map calcOne).sum = 2446 := by decide +kernel
def u125 : List ℕ := [226099283596876731072,375979079193619346112,76238074073823072960]
theorem v125 : (u125.map calcOne).sum = 2364 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
