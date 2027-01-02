module
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

theorem q7p20 : lastCheck [0,5,81,84,170,255] 32 20 = true := by decide +kernel
theorem q7p21 : lastCheck [0,5,81,84,170,255] 32 21 = true := by decide +kernel
theorem q7p22 : lastCheck [0,5,81,84,170,255] 32 22 = true := by decide +kernel
theorem q7p23 : lastCheck [0,5,81,84,170,255] 32 23 = true := by decide +kernel

end LeapsInBounds.Proofs.FourTen
