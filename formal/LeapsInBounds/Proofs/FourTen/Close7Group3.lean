module
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

theorem q7p12 : lastCheck [0,5,81,84,170,255] 32 12 = true := by decide +kernel
theorem q7p13 : lastCheck [0,5,81,84,170,255] 32 13 = true := by decide +kernel
theorem q7p14 : lastCheck [0,5,81,84,170,255] 32 14 = true := by decide +kernel
theorem q7p15 : lastCheck [0,5,81,84,170,255] 32 15 = true := by decide +kernel

end LeapsInBounds.Proofs.FourTen
