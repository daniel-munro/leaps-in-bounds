module
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

theorem q7p8 : lastCheck [0,5,81,84,170,255] 32 8 = true := by decide +kernel
theorem q7p9 : lastCheck [0,5,81,84,170,255] 32 9 = true := by decide +kernel
theorem q7p10 : lastCheck [0,5,81,84,170,255] 32 10 = true := by decide +kernel
theorem q7p11 : lastCheck [0,5,81,84,170,255] 32 11 = true := by decide +kernel

end LeapsInBounds.Proofs.FourTen
