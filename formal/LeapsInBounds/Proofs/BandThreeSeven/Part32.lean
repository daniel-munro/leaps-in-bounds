module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u224 : List ℕ := [446254685740585455744,230658078506081849472,378214016628529303680,598421738135413854336]
theorem v224 : (u224.map calcOne).sum = 1969 := by decide +kernel
def u225 : List ℕ := [448560528612360196224,450865808671620468864,377114579698824515712]
theorem v225 : (u225.map calcOne).sum = 2226 := by decide +kernel
def u226 : List ℕ := [303363904879888961664,523571626386773512320]
theorem v226 : (u226.map calcOne).sum = 1193 := by decide +kernel
def u227 : List ℕ := [78491580264023335104,741403145071617642624,671057195900301217920]
theorem v227 : (u227.map calcOne).sum = 2367 := by decide +kernel
def u228 : List ℕ := [80797423135798075584,743708987943392383104,669958313124456829056]
theorem v228 : (u228.map calcOne).sum = 1786 := by decide +kernel
def u229 : List ℕ := [152242246425345003840,302158070821203742848,669921730450535747712]
theorem v229 : (u229.map calcOne).sum = 2479 := by decide +kernel
def u230 : List ℕ := [448615117509152739456,596171055631600193664,301059188045359353984,668822847674691358848]
theorem v230 : (u230.map calcOne).sum = 2397 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
