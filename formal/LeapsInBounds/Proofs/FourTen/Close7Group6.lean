module
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000

theorem q7p24 : lastCheck [0,5,81,84,170,255] 32 24 = true := by decide +kernel
theorem q7p25 : lastCheck [0,5,81,84,170,255] 32 25 = true := by decide +kernel
theorem q7p26 : lastCheck [0,5,81,84,170,255] 32 26 = true := by decide +kernel
theorem q7p27 : lastCheck [0,5,81,84,170,255] 32 27 = true := by decide +kernel

end LeapsInBounds.Proofs.FourTen
