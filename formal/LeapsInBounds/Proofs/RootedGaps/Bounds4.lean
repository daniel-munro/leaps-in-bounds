module
public import LeapsInBounds.Proofs.RootedGaps.Rows
import LeapsInBounds.Proofs.StampFoldingSmall
import LeapsInBounds.Proofs.StampFoldingCount

/- The kernel checks the core table and each numerical specialization. -/
namespace LeapsInBounds.Proofs.RootedGaps
open Folding Gaps.Audit
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem checked_4_0 :
    coreOK 4 false true (table 4 false true 72) 72 = true := by decide +kernel

public theorem upper_4_14 : UpperBound 4 14
    1795201346077914321280816130441609216 := by
  have h := certify (m:=4) (n:=13) (R:=72) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_four (by decide) (by decide) (by decide) verified_rows checked_4_0
  have e : proposed 4 (4*(13+1)) 16 (table 4 false true 72) false =
      1795201346077914321280816130441609216 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 4 14) e) h

public theorem upper_4_16 : UpperBound 4 16
    128925216001774794963875973817305535610880 := by
  have h := certify (m:=4) (n:=15) (R:=72) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_four (by decide) (by decide) (by decide) verified_rows checked_4_0
  have e : proposed 4 (4*(15+1)) 16 (table 4 false true 72) false =
      128925216001774794963875973817305535610880 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 4 16) e) h

public theorem upper_4_18 : UpperBound 4 18
    8290146335128768274179284430343585497774817280 := by
  have h := certify (m:=4) (n:=17) (R:=72) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_four (by decide) (by decide) (by decide) verified_rows checked_4_0
  have e : proposed 4 (4*(17+1)) 16 (table 4 false true 72) false =
      8290146335128768274179284430343585497774817280 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 4 18) e) h

private theorem checked_4_1 :
    coreOK 4 true true (table 4 true true 68) 68 = true := by decide +kernel

public theorem upper_4_13 : UpperBound 4 13
    41299728672692644474092415043681280 := by
  have h := certify (m:=4) (n:=12) (R:=68) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_four (by decide) (by decide) (by decide) verified_rows checked_4_1
  have e : proposed 4 (4*(12+1)) 16 (table 4 true true 68) true =
      41299728672692644474092415043681280 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 4 13) e) h

public theorem upper_4_15 : UpperBound 4 15
    2987774022786350099674362549656993280000 := by
  have h := certify (m:=4) (n:=14) (R:=68) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_four (by decide) (by decide) (by decide) verified_rows checked_4_1
  have e : proposed 4 (4*(14+1)) 16 (table 4 true true 68) true =
      2987774022786350099674362549656993280000 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 4 15) e) h

public theorem upper_4_17 : UpperBound 4 17
    193207577131381964799387875275877638379089920 := by
  have h := certify (m:=4) (n:=16) (R:=68) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_four (by decide) (by decide) (by decide) verified_rows checked_4_1
  have e : proposed 4 (4*(16+1)) 16 (table 4 true true 68) true =
      193207577131381964799387875275877638379089920 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 4 17) e) h

end LeapsInBounds.Proofs.RootedGaps
