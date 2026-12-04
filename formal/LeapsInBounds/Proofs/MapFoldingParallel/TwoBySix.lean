module

public import LeapsInBounds.Proofs.MapFoldingTranspose
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Block001
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Block002
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Block003
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Block004
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Block005
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Block006
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Block007
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Block008
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Block009
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Block010

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix

open Folding MapFoldingIntervals

private def plan : List (List ℕ × ℕ) :=
  [(block001, 86),
   (block002, 38),
   (block003, 119),
   (block004, 86),
   (block005, 109),
   (block006, 109),
   (block007, 86),
   (block008, 119),
   (block009, 38),
   (block010, 86)]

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
   block010_count, True.intro⟩

private theorem normalized : countGaps (prefixTable ++ suffixTable) 1 0 16 = 876 :=
  assemble prefixTable suffixTable 6 16777216 plan 876 rfl rfl prefix_eq plan_checked rfl

theorem exact_2_6 : count 2 6 = 10512 :=
  (MapFoldingTranspose.count_transpose 2 6).trans
    (count_from_table 6 2 (by decide) (by decide) (prefixTable ++ suffixTable) 876 10512 table_eq normalized rfl)

theorem upper_2_6 : UpperBound 2 6 10512 := Nat.le_of_eq exact_2_6

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix
