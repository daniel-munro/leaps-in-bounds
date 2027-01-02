module
public import LeapsInBounds.Proofs.BandFourSix.Cap3_6P0
public import LeapsInBounds.Proofs.BandFourSix.Cap3_6P1
public import LeapsInBounds.Proofs.BandFourSix.Cap3_6P2

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap3_6
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
private def plan : List (List ℕ × ℕ) := [(x0,2858),(x1,3428),(x2,2646),(x3,2750),(x4,3213),(x5,3953),(x6,3555),(x7,2757),(x8,2239),(x9,3764),(x10,3462),(x11,3674),(x12,3111),(x13,3437),(x14,1700),(x15,3228),(x16,2099),(x17,1901),(x18,2237)]
private theorem verified : BlockCounts (batch 6 3 4) plan :=
  ⟨y0,y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,y12,y13,y14,y15,y16,y17,y18,True.intro⟩
private theorem cover : starts 6 3 4 = plan.flatMap Prod.fst := by decide +kernel
theorem cap : H 2 5 = 112024 :=
  close 5 2 4 112024 plan (by decide +kernel) (by decide +kernel)
    (by decide +kernel) cover verified (by decide +kernel)
end LeapsInBounds.Proofs.BandFourSix.Small.Cap3_6
