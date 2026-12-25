import LeapsInBounds.Proofs.B410.Lifts

namespace LeapsInBounds.Proofs.B410.Trace

open Balance

def ws7 : List Window := windowsOf 31 (number ["r?H0@4`.W$<tTTdOD1K7D88Ym6<Px1e*<WDpS]G#","4EEJq;SW*G#HP:nOpAt2kHi1M.[Enl>tddF/F"])
def xs7 : List ℕ := masksOf 23 (number ["$:jRliYKFI8^iF-e4$.HWUueteTaPtp3ww;-cqVe","C;*>"])
theorem trim7 : screens 0x8688788a7688 ws7 xs7 (number ["@Vnna0.[I,vWx.cgHQWp)cxFDSFFQWAm&oPjhquwQvJIBaH_",
  "'r>MX6X0`P&aYv'Qk5A<qYm/mBm5l6,.vLQOXXNnc8I9vU/a","7K]Vp`(0]wsuC8spp@xIT,Zh88g'UjX9IuFW*bNQMa%ZCejk",
  "b=eI1LS>t2I7&Av3bf*/tS%2OKcVeXeGh'uq6QSsHjY3Jd_Z","2kSt(PK/,GQ3IdB[bx/"]) = true := by decide +kernel

theorem deny7 : Denied 5 0x8688788a7688 := by
  refine profileDenied (r:=number ["1fg<'=G>0B)]nd:=cMeas#=x[DcM@S9k=6W$*1n,","a'Mi9)6@9Y3;qL4=^;*4x_w$"]) trim7
    (joinRows ?_ (joinRows (joinRows ?_ ?_) ?_))
  all_goals decide +kernel
