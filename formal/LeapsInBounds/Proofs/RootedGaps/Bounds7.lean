module
public import LeapsInBounds.Proofs.RootedGaps.Rows
import LeapsInBounds.Proofs.StampFoldingSmall
import LeapsInBounds.Proofs.StampFoldingCount

/- The kernel checks the core table and each numerical specialization. -/
namespace LeapsInBounds.Proofs.RootedGaps
open Folding Gaps.Audit
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem checked_7_0 :
    coreOK 7 false true (table 7 false true 126) 126 = true := by decide +kernel

public theorem upper_7_8 : UpperBound 7 8
    22732330802483060110586372081816709365760 := by
  have h := certify (m:=7) (n:=7) (R:=126) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_seven (by decide) (by decide) (by decide) verified_rows checked_7_0
  have e : proposed 7 (7*(7+1)) 462 (table 7 false true 126) false =
      22732330802483060110586372081816709365760 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 7 8) e) h

public theorem upper_7_10 : UpperBound 7 10
    50629453562017185683572309918469942029183038259200 := by
  have h := certify (m:=7) (n:=9) (R:=126) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_seven (by decide) (by decide) (by decide) verified_rows checked_7_0
  have e : proposed 7 (7*(9+1)) 462 (table 7 false true 126) false =
      50629453562017185683572309918469942029183038259200 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 7 10) e) h

public theorem upper_7_12 : UpperBound 7 12
    51204316709670939845555834465638680133772850006799574630400 := by
  have h := certify (m:=7) (n:=11) (R:=126) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_seven (by decide) (by decide) (by decide) verified_rows checked_7_0
  have e : proposed 7 (7*(11+1)) 462 (table 7 false true 126) false =
      51204316709670939845555834465638680133772850006799574630400 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 7 12) e) h

public theorem upper_7_14 : UpperBound 7 14
    31854714875472758509717176578199643677832941093298235907795792691200 := by
  have h := certify (m:=7) (n:=13) (R:=126) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_seven (by decide) (by decide) (by decide) verified_rows checked_7_0
  have e : proposed 7 (7*(13+1)) 462 (table 7 false true 126) false =
      31854714875472758509717176578199643677832941093298235907795792691200 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 7 14) e) h

public theorem upper_7_16 : UpperBound 7 16
    14240225875686711542718279692165335307620589867432388346021132796760560762880 := by
  have h := certify (m:=7) (n:=15) (R:=126) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_seven (by decide) (by decide) (by decide) verified_rows checked_7_0
  have e : proposed 7 (7*(15+1)) 462 (table 7 false true 126) false =
      14240225875686711542718279692165335307620589867432388346021132796760560762880 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 7 16) e) h

public theorem upper_7_18 : UpperBound 7 18
    5009021786389246934788644486054290418042951819672009952680706495651869764498164285440 := by
  have h := certify (m:=7) (n:=17) (R:=126) (odd:=false) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_seven (by decide) (by decide) (by decide) verified_rows checked_7_0
  have e : proposed 7 (7*(17+1)) 462 (table 7 false true 126) false =
      5009021786389246934788644486054290418042951819672009952680706495651869764498164285440 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 7 18) e) h

private theorem checked_7_1 :
    coreOK 7 true true (table 7 true true 119) 119 = true := by decide +kernel

public theorem upper_7_9 : UpperBound 7 9
    108825537529847636980196445121008216786868961280 := by
  have h := certify (m:=7) (n:=8) (R:=119) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_seven (by decide) (by decide) (by decide) verified_rows checked_7_1
  have e : proposed 7 (7*(8+1)) 462 (table 7 true true 119) true =
      108825537529847636980196445121008216786868961280 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 7 9) e) h

public theorem upper_7_11 : UpperBound 7 11
    116894915780085979641644949291425402202647756089247170560 := by
  have h := certify (m:=7) (n:=10) (R:=119) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_seven (by decide) (by decide) (by decide) verified_rows checked_7_1
  have e : proposed 7 (7*(10+1)) 462 (table 7 true true 119) true =
      116894915780085979641644949291425402202647756089247170560 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 7 11) e) h

public theorem upper_7_13 : UpperBound 7 13
    75865446144928534761733926181755431635521439521960546877960796160 := by
  have h := certify (m:=7) (n:=12) (R:=119) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_seven (by decide) (by decide) (by decide) verified_rows checked_7_1
  have e : proposed 7 (7*(12+1)) 462 (table 7 true true 119) true =
      75865446144928534761733926181755431635521439521960546877960796160 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 7 13) e) h

public theorem upper_7_15 : UpperBound 7 15
    34996856970982490668203010729635279296029029618936101191733326665885235200 := by
  have h := certify (m:=7) (n:=14) (R:=119) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_seven (by decide) (by decide) (by decide) verified_rows checked_7_1
  have e : proposed 7 (7*(14+1)) 462 (table 7 true true 119) true =
      34996856970982490668203010729635279296029029618936101191733326665885235200 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 7 15) e) h

public theorem upper_7_17 : UpperBound 7 17
    12612481985170084057286603893291748928137435748007114721960296919109547045237432320 := by
  have h := certify (m:=7) (n:=16) (R:=119) (odd:=true) (ban:=true) (by decide) (by decide) (by decide)
    (by decide) StampFoldingCount.upper_seven (by decide) (by decide) (by decide) verified_rows checked_7_1
  have e : proposed 7 (7*(16+1)) 462 (table 7 true true 119) true =
      12612481985170084057286603893291748928137435748007114721960296919109547045237432320 := by decide +kernel
  exact Eq.mp (congrArg (UpperBound 7 17) e) h

end LeapsInBounds.Proofs.RootedGaps
