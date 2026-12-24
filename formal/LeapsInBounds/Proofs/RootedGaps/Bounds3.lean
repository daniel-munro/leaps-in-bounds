module
public import LeapsInBounds.Proofs.RootedGaps.Rows
import LeapsInBounds.Proofs.StampFoldingSmall
import LeapsInBounds.Proofs.StampFoldingCount

/- The kernel checks the core table and each numerical specialization. -/
namespace LeapsInBounds.Proofs.RootedGaps
open Folding Gaps.Audit
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem checked_3_0 :
    coreOK 3 false true (table 3 false true 54) 54 = true := by decide +kernel

public theorem upper_3_16 : UpperBound 3 16
    429739141135633653942934880256 := by
  have h := certify (m:=3) (n:=15) (R:=54) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingSmall.upper_three (by decide) (by decide) (by decide) verified_rows checked_3_0
  have e : proposed 3 (3*(15+1)) 6 (table 3 false true 54) false =
      429739141135633653942934880256 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 3 16) e) h

public theorem upper_3_18 : UpperBound 3 18
    1571235678375791833526889022193664 := by
  have h := certify (m:=3) (n:=17) (R:=54) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingSmall.upper_three (by decide) (by decide) (by decide) verified_rows checked_3_0
  have e : proposed 3 (3*(17+1)) 6 (table 3 false true 54) false =
      1571235678375791833526889022193664 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 3 18) e) h

private theorem checked_3_1 :
    coreOK 3 true true (table 3 true true 51) 51 = true := by decide +kernel

public theorem upper_3_17 : UpperBound 3 17
    80320566560679216308476559430720 := by
  have h := certify (m:=3) (n:=16) (R:=51) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingSmall.upper_three (by decide) (by decide) (by decide) verified_rows checked_3_1
  have e : proposed 3 (3*(16+1)) 6 (table 3 true true 51) true =
      80320566560679216308476559430720 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 3 17) e) h

end LeapsInBounds.Proofs.RootedGaps
