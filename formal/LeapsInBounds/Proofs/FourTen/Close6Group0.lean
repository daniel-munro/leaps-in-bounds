module
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

theorem q6p0 : lastCheck [0,5,80,106,154,255] 8 0 = true := by decide +kernel
theorem q6p1 : lastCheck [0,5,80,106,154,255] 8 1 = true := by decide +kernel
theorem q6p2 : lastCheck [0,5,80,106,154,255] 8 2 = true := by decide +kernel
theorem q6p3 : lastCheck [0,5,80,106,154,255] 8 3 = true := by decide +kernel

end LeapsInBounds.Proofs.FourTen
