module
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

theorem q7p4 : lastCheck [0,5,81,84,170,255] 32 4 = true := by decide +kernel
theorem q7p5 : lastCheck [0,5,81,84,170,255] 32 5 = true := by decide +kernel
theorem q7p6 : lastCheck [0,5,81,84,170,255] 32 6 = true := by decide +kernel
theorem q7p7 : lastCheck [0,5,81,84,170,255] 32 7 = true := by decide +kernel

end LeapsInBounds.Proofs.FourTen
