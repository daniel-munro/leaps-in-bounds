module
public import LeapsInBounds.Proofs.BandFourSix.Cap4_5P0
public import LeapsInBounds.Proofs.BandFourSix.Cap4_5P1
public import LeapsInBounds.Proofs.BandFourSix.Cap4_5P2
public import LeapsInBounds.Proofs.BandFourSix.Cap4_5P3
public import LeapsInBounds.Proofs.BandFourSix.Cap4_5P4
public import LeapsInBounds.Proofs.BandFourSix.Cap4_5P5
public import LeapsInBounds.Proofs.BandFourSix.Cap4_5P6
public import LeapsInBounds.Proofs.BandFourSix.Cap4_5P7

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds Strip64Intervals
set_option maxRecDepth 70000
set_option maxHeartbeats 15000000
private def plan : List (List ℕ × ℕ) := [(x0,2556),(x1,3587),(x2,2164),(x3,2829),(x4,2859),(x5,2807),(x6,2692),(x7,1009),(x8,3549),(x9,3667),(x10,3697),(x11,2270),(x12,2362),(x13,3399),(x14,3515),(x15,3298),(x16,3433),(x17,1322),(x18,3032),(x19,2515),(x20,2991),(x21,2216),(x22,3151),(x23,3647),(x24,2063),(x25,3351),(x26,3628),(x27,2253),(x28,2166),(x29,2976),(x30,3134),(x31,3579),(x32,2367),(x33,3498),(x34,3492),(x35,3522),(x36,3295),(x37,3033),(x38,3587),(x39,2747),(x40,2355),(x41,2932),(x42,2967),(x43,2037),(x44,3380),(x45,2731),(x46,3202),(x47,3270),(x48,3685),(x49,2313),(x50,3657),(x51,2628),(x52,1083)]
private theorem verified : BlockCounts (batch 5 4 6) plan :=
  ⟨y0,y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,y12,y13,y14,y15,y16,y17,y18,y19,y20,y21,y22,y23,y24,y25,y26,y27,y28,y29,y30,y31,y32,y33,y34,y35,y36,y37,y38,y39,y40,y41,y42,y43,y44,y45,y46,y47,y48,y49,y50,y51,y52,True.intro⟩
private theorem cover : starts 5 4 6 = plan.flatMap Prod.fst := by decide +kernel
theorem cap : H 3 4 = 306996 :=
  close 4 3 6 306996 plan (by decide +kernel) (by decide +kernel)
    (by decide +kernel) cover verified (by decide +kernel)
end LeapsInBounds.Proofs.BandFourSix.Small.Cap4_5
