module
public import LeapsInBounds.Proofs.FourTen.Close7Group0
public import LeapsInBounds.Proofs.FourTen.Close7Group1
public import LeapsInBounds.Proofs.FourTen.Close7Group2
public import LeapsInBounds.Proofs.FourTen.Close7Group3
public import LeapsInBounds.Proofs.FourTen.Close7Group4
public import LeapsInBounds.Proofs.FourTen.Close7Group5
public import LeapsInBounds.Proofs.FourTen.Close7Group6
public import LeapsInBounds.Proofs.FourTen.Close7Group7
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem closed7 : ¬Candidate [0,5,81,84,170,255] :=
  last_reject (d := 32) (by decide) (by decide)
    (.cons q7p31 (
     .cons q7p30 (
     .cons q7p29 (
     .cons q7p28 (
     .cons q7p27 (
     .cons q7p26 (
     .cons q7p25 (
     .cons q7p24 (
     .cons q7p23 (
     .cons q7p22 (
     .cons q7p21 (
     .cons q7p20 (
     .cons q7p19 (
     .cons q7p18 (
     .cons q7p17 (
     .cons q7p16 (
     .cons q7p15 (
     .cons q7p14 (
     .cons q7p13 (
     .cons q7p12 (
     .cons q7p11 (
     .cons q7p10 (
     .cons q7p9 (
     .cons q7p8 (
     .cons q7p7 (
     .cons q7p6 (
     .cons q7p5 (
     .cons q7p4 (
     .cons q7p3 (
     .cons q7p2 (
     .cons q7p1 (
     .cons q7p0 (.zero)))))))))))))))))))))))))))))))))

end LeapsInBounds.Proofs.FourTen
