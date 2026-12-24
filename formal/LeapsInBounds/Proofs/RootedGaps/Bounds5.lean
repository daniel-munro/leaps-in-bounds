module
public import LeapsInBounds.Proofs.RootedGaps.Rows
import LeapsInBounds.Proofs.StampFoldingSmall
import LeapsInBounds.Proofs.StampFoldingCount

/- The kernel checks the core table and each numerical specialization. -/
namespace LeapsInBounds.Proofs.RootedGaps
open Folding Gaps.Audit
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem checked_5_0 :
    coreOK 5 false true (table 5 false true 90) 90 = true := by decide +kernel

public theorem upper_5_12 : UpperBound 5 12
    25923643388481633296804496835989759590400 := by
  have h := certify (m:=5) (n:=11) (R:=90) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_five (by decide) (by decide) (by decide) verified_rows checked_5_0
  have e : proposed 5 (5*(11+1)) 50 (table 5 false true 90) false =
      25923643388481633296804496835989759590400 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 5 12) e) h

public theorem upper_5_14 : UpperBound 5 14
    42296078911906825136216324986083058584518656000 := by
  have h := certify (m:=5) (n:=13) (R:=90) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_five (by decide) (by decide) (by decide) verified_rows checked_5_0
  have e : proposed 5 (5*(13+1)) 50 (table 5 false true 90) false =
      42296078911906825136216324986083058584518656000 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 5 14) e) h

public theorem upper_5_16 : UpperBound 5 16
    55837033404230481169160128482459213768830284516556800 := by
  have h := certify (m:=5) (n:=15) (R:=90) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_five (by decide) (by decide) (by decide) verified_rows checked_5_0
  have e : proposed 5 (5*(15+1)) 50 (table 5 false true 90) false =
      55837033404230481169160128482459213768830284516556800 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 5 16) e) h

public theorem upper_5_18 : UpperBound 5 18
    63227400151979952652448389905666213093579114879868639641600 := by
  have h := certify (m:=5) (n:=17) (R:=90) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_five (by decide) (by decide) (by decide) verified_rows checked_5_0
  have e : proposed 5 (5*(17+1)) 50 (table 5 false true 90) false =
      63227400151979952652448389905666213093579114879868639641600 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 5 18) e) h

private theorem checked_5_1 :
    coreOK 5 true true (table 5 true true 85) 85 = true := by decide +kernel

public theorem upper_5_11 : UpperBound 5 11
    269958185184378652612929559847851084800 := by
  have h := certify (m:=5) (n:=10) (R:=85) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_five (by decide) (by decide) (by decide) verified_rows checked_5_1
  have e : proposed 5 (5*(10+1)) 50 (table 5 true true 85) true =
      269958185184378652612929559847851084800 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 5 11) e) h

public theorem upper_5_13 : UpperBound 5 13
    449598332917497384600868852294076346612211200 := by
  have h := certify (m:=5) (n:=12) (R:=85) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_five (by decide) (by decide) (by decide) verified_rows checked_5_1
  have e : proposed 5 (5*(12+1)) 50 (table 5 true true 85) true =
      449598332917497384600868852294076346612211200 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 5 13) e) h

public theorem upper_5_15 : UpperBound 5 15
    602657568344837541424777484816625063508155930624000 := by
  have h := certify (m:=5) (n:=14) (R:=85) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_five (by decide) (by decide) (by decide) verified_rows checked_5_1
  have e : proposed 5 (5*(14+1)) 50 (table 5 true true 85) true =
      602657568344837541424777484816625063508155930624000 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 5 15) e) h

public theorem upper_5_17 : UpperBound 5 17
    690512468735745553068227798426053021808110710872153836800 := by
  have h := certify (m:=5) (n:=16) (R:=85) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_five (by decide) (by decide) (by decide) verified_rows checked_5_1
  have e : proposed 5 (5*(16+1)) 50 (table 5 true true 85) true =
      690512468735745553068227798426053021808110710872153836800 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 5 17) e) h

end LeapsInBounds.Proofs.RootedGaps
