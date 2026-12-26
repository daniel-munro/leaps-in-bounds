import LeapsInBounds.Proofs.B410.Lifts

namespace LeapsInBounds.Proofs.B410.Trace

open Balance

def ws4 : List Window := windowsOf 29 (number ["tr`Ho/:ln.lXw66[J*;*>I%_+-*V&DVHrHSB]a(7","FZ4Z(0QJB@r-QUXp[rJqwpoGr4w-TOTJ"])
def xs4 : List ℕ := masksOf 22 (number ["%8C_FR3(0YMNch64D6tWPfj*JCK_1+a`84s2xWAT","Ai"])
theorem trim4 : screens 0x8677888a7788 ws4 xs4 (number ["-:Zqm-F^C6,Hx<4?7O]`5B+2=_llPx59-=[WM>+k%LcR%W7E",
  "4rb#$h4t/oZRHqZfhjk#(8QV5o@)H80ErJ#ZDr.0>Ew0#srn",";#j$3ou'Evt/wF64T2nteKp/D@/ccD0Re<A%_NgYGU8k`sZ^",
  "sd,&I[/5Uvq7@J*l^:ACqH.3E=11:,omSr)#YAW.(/l?g'lG","AVuc*X;c+j$1qxts;:0cC2L_lcFp=wSA&[.XTkW_4[2lBqpS",
  ")6;GtSrd-$FVD/WG3*D29/hW@7q&q8_;-DkBaa&j[,?"]) = true := by decide +kernel

def order4 := number ["%Qhxm<S=a#KgifEb#lveKrTwDdb'ZcXl)^C>`,mh","h%>N`vKfh7HU5M;;hqq+4J3"]
def root4 := profileJob 0x8677888a7788 ws4 xs4 order4

lemma win4_0 : win (takeRow root4) = true := by
  refine joinRows (joinRows ?_ ?_) (joinRows (joinRows ?_ ?_) ?_)
  all_goals decide +kernel
