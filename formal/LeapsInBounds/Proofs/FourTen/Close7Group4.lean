module
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

theorem q7p16 : lastCheck [0,5,81,84,170,255] 32 16 = true := by decide +kernel
theorem q7p17 : lastCheck [0,5,81,84,170,255] 32 17 = true := by decide +kernel
theorem q7p18 : lastCheck [0,5,81,84,170,255] 32 18 = true := by decide +kernel
theorem q7p19 : lastCheck [0,5,81,84,170,255] 32 19 = true := by decide +kernel

end LeapsInBounds.Proofs.FourTen
