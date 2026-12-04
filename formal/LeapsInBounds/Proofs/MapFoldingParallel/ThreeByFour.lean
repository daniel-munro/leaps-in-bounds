module

public import LeapsInBounds.Proofs.MapFoldingTranspose
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block001
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block002
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block003
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block004
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block005
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block006
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block007
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block008
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block009
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block010
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block011
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Block012

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

open Folding MapFoldingIntervals MapFoldingMasks

private def plan : List (List ℕ × ℕ) :=
  [(block001, 109),
   (block002, 109),
   (block003, 111),
   (block004, 107),
   (block005, 108),
   (block006, 114),
   (block007, 107),
   (block008, 109),
   (block009, 99),
   (block010, 115),
   (block011, 111),
   (block012, 97)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem prefix_eq : frontier prefixTable 1 0 16 = plan.flatMap Prod.fst := by rfl

private theorem plan_checked : BlockCounts totals plan :=
  ⟨block001_count,
   block002_count,
   block003_count,
   block004_count,
   block005_count,
   block006_count,
   block007_count,
   block008_count,
   block009_count,
   block010_count,
   block011_count,
   block012_count, True.intro⟩

private theorem normalized : countGaps (prefixTable ++ suffixTable) 1 0 16 = 1296 :=
  assembleMasked prefixTable suffixTable 9 68719476736 plan 1296
    rfl rfl prefix_eq plan_checked rfl

theorem exact_3_4 : count 3 4 = 15552 :=
  (MapFoldingTranspose.count_transpose 3 4).trans
    (count_from_table 4 3 (by decide) (by decide) (prefixTable ++ suffixTable)
    1296 15552 table_eq normalized rfl)

theorem upper_3_4 : UpperBound 3 4 15552 := Nat.le_of_eq exact_3_4

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
