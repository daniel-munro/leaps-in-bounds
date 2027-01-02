module
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

theorem q7p0 : lastCheck [0,5,81,84,170,255] 32 0 = true := by decide +kernel
theorem q7p1 : lastCheck [0,5,81,84,170,255] 32 1 = true := by decide +kernel
theorem q7p2 : lastCheck [0,5,81,84,170,255] 32 2 = true := by decide +kernel
theorem q7p3 : lastCheck [0,5,81,84,170,255] 32 3 = true := by decide +kernel

end LeapsInBounds.Proofs.FourTen
