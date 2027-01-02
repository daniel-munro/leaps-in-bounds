module
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

theorem q7p28 : lastCheck [0,5,81,84,170,255] 32 28 = true := by decide +kernel
theorem q7p29 : lastCheck [0,5,81,84,170,255] 32 29 = true := by decide +kernel
theorem q7p30 : lastCheck [0,5,81,84,170,255] 32 30 = true := by decide +kernel
theorem q7p31 : lastCheck [0,5,81,84,170,255] 32 31 = true := by decide +kernel

end LeapsInBounds.Proofs.FourTen
