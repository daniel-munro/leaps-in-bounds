module

public import LeapsInBounds.Proofs.MapFoldingTranspose
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive.Block001
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive.Block002
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive.Block003
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive.Block004
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive.Block005

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive

open Folding MapFoldingIntervals

private def plan : List (List ℕ × ℕ) :=
  [(block001, 30),
   (block002, 46),
   (block003, 46),
   (block004, 46),
   (block005, 30)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem prefix_eq : frontier prefixTable 1 0 16 = plan.flatMap Prod.fst := by rfl

private theorem plan_checked : BlockCounts totals plan :=
  ⟨block001_count,
   block002_count,
   block003_count,
   block004_count,
   block005_count, True.intro⟩

private theorem normalized : countGaps (prefixTable ++ suffixTable) 1 0 16 = 198 :=
  assemble prefixTable suffixTable 5 1048576 plan 198 rfl rfl prefix_eq plan_checked rfl

theorem exact_2_5 : count 2 5 = 1980 :=
  (MapFoldingTranspose.count_transpose 2 5).trans
    (count_from_table 5 2 (by decide) (by decide) (prefixTable ++ suffixTable) 198 1980 table_eq normalized rfl)

theorem upper_2_5 : UpperBound 2 5 1980 := Nat.le_of_eq exact_2_5

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive
