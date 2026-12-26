module
public import LeapsInBounds.Proofs.RootedGaps.Rows
import LeapsInBounds.Proofs.StampFoldingSmall
import LeapsInBounds.Proofs.StampFoldingCount

/- The kernel checks the core table and each numerical specialization. -/
namespace LeapsInBounds.Proofs.RootedGaps
open Folding Gaps.Audit
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem checked_6_0 :
    coreOK 6 false true (table 6 false true 108) 108 = true := by decide +kernel

public theorem upper_6_10 : UpperBound 6 10
    694437257337351939165163600740574801428480 := by
  have h := certify (m:=6) (n:=9) (R:=108) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_six (by decide) (by decide) (by decide) verified_rows checked_6_0
  have e : proposed 6 (6*(9+1)) 144 (table 6 false true 108) false =
      694437257337351939165163600740574801428480 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 6 10) e) h

public theorem upper_6_12 : UpperBound 6 12
    32955604869610419168904090345837244594386718687232 := by
  have h := certify (m:=6) (n:=11) (R:=108) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_six (by decide) (by decide) (by decide) verified_rows checked_6_0
  have e : proposed 6 (6*(11+1)) 144 (table 6 false true 108) false =
      32955604869610419168904090345837244594386718687232 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 6 12) e) h

public theorem upper_6_14 : UpperBound 6 14
    1049613272253544109178079973839966879757334679174804144128 := by
  have h := certify (m:=6) (n:=13) (R:=108) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_six (by decide) (by decide) (by decide) verified_rows checked_6_0
  have e : proposed 6 (6*(13+1)) 144 (table 6 false true 108) false =
      1049613272253544109178079973839966879757334679174804144128 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 6 14) e) h

public theorem upper_6_16 : UpperBound 6 16
    25492280888590742474992014582994229183134601727743887762413060096 := by
  have h := certify (m:=6) (n:=15) (R:=108) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_six (by decide) (by decide) (by decide) verified_rows checked_6_0
  have e : proposed 6 (6*(15+1)) 144 (table 6 false true 108) false =
      25492280888590742474992014582994229183134601727743887762413060096 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 6 16) e) h

public theorem upper_6_18 : UpperBound 6 18
    508670264259813726864279173726753085824116292654413131772799812217339904 := by
  have h := certify (m:=6) (n:=17) (R:=108) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_six (by decide) (by decide) (by decide) verified_rows checked_6_0
  have e : proposed 6 (6*(17+1)) 144 (table 6 false true 108) false =
      508670264259813726864279173726753085824116292654413131772799812217339904 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 6 18) e) h

private theorem checked_6_1 :
    coreOK 6 true true (table 6 true true 102) 102 = true := by decide +kernel

public theorem upper_6_9 : UpperBound 6 9
    3217779311262936847361245426108100050944 := by
  have h := certify (m:=6) (n:=8) (R:=102) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_six (by decide) (by decide) (by decide) verified_rows checked_6_1
  have e : proposed 6 (6*(8+1)) 144 (table 6 true true 102) true =
      3217779311262936847361245426108100050944 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 6 9) e) h

public theorem upper_6_11 : UpperBound 6 11
    159681910147459830817997994597447378632872820736 := by
  have h := certify (m:=6) (n:=10) (R:=102) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_six (by decide) (by decide) (by decide) verified_rows checked_6_1
  have e : proposed 6 (6*(10+1)) 144 (table 6 true true 102) true =
      159681910147459830817997994597447378632872820736 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 6 11) e) h

public theorem upper_6_13 : UpperBound 6 13
    5247927930361205472674113312409739263004948691854950400 := by
  have h := certify (m:=6) (n:=12) (R:=102) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_six (by decide) (by decide) (by decide) verified_rows checked_6_1
  have e : proposed 6 (6*(12+1)) 144 (table 6 true true 102) true =
      5247927930361205472674113312409739263004948691854950400 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 6 13) e) h

public theorem upper_6_15 : UpperBound 6 15
    130462731500445000436591394248787960018242897567342945218723840 := by
  have h := certify (m:=6) (n:=14) (R:=102) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_six (by decide) (by decide) (by decide) verified_rows checked_6_1
  have e : proposed 6 (6*(14+1)) 144 (table 6 true true 102) true =
      130462731500445000436591394248787960018242897567342945218723840 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 6 15) e) h

public theorem upper_6_17 : UpperBound 6 17
    2650521695760460111565742690487441421956527972181415403392740335747072 := by
  have h := certify (m:=6) (n:=16) (R:=102) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_six (by decide) (by decide) (by decide) verified_rows checked_6_1
  have e : proposed 6 (6*(16+1)) 144 (table 6 true true 102) true =
      2650521695760460111565742690487441421956527972181415403392740335747072 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 6 17) e) h

end LeapsInBounds.Proofs.RootedGaps
