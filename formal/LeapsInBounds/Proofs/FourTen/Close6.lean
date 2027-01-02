module
public import LeapsInBounds.Proofs.FourTen.Close6Group0
public import LeapsInBounds.Proofs.FourTen.Close6Group1
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem closed6 : ¬Candidate [0,5,80,106,154,255] :=
  last_reject (d := 8) (by decide) (by decide)
    (.cons q6p7 (
     .cons q6p6 (
     .cons q6p5 (
     .cons q6p4 (
     .cons q6p3 (
     .cons q6p2 (
     .cons q6p1 (
     .cons q6p0 (.zero)))))))))

end LeapsInBounds.Proofs.FourTen
