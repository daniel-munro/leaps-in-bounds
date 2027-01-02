module
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

theorem q6p4 : lastCheck [0,5,80,106,154,255] 8 4 = true := by decide +kernel
theorem q6p5 : lastCheck [0,5,80,106,154,255] 8 5 = true := by decide +kernel
theorem q6p6 : lastCheck [0,5,80,106,154,255] 8 6 = true := by decide +kernel
theorem q6p7 : lastCheck [0,5,80,106,154,255] 8 7 = true := by decide +kernel

end LeapsInBounds.Proofs.FourTen
