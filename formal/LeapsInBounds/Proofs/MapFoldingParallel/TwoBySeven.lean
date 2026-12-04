module

public import LeapsInBounds.Proofs.MapFoldingTranspose
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block001
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block002
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block003
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block004
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block005
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block006
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block007
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block008
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block009
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block010
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block011
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block012
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block013
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block014
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block015
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block016
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block017
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block018
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block019
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block020
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block021
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block022
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block023
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block024
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block025
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block026
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block027
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block028
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block029
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block030
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block031
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block032
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block033
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block034
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block035
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block036
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block037
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Block038

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

open Folding MapFoldingIntervals

private def plan : List (List ℕ × ℕ) :=
  [(block001, 178),
   (block002, 108),
   (block003, 52),
   (block004, 89),
   (block005, 186),
   (block006, 110),
   (block007, 44),
   (block008, 194),
   (block009, 92),
   (block010, 184),
   (block011, 89),
   (block012, 108),
   (block013, 52),
   (block014, 178),
   (block015, 112),
   (block016, 111),
   (block017, 125),
   (block018, 48),
   (block019, 111),
   (block020, 111),
   (block021, 48),
   (block022, 125),
   (block023, 111),
   (block024, 112),
   (block025, 178),
   (block026, 52),
   (block027, 108),
   (block028, 89),
   (block029, 184),
   (block030, 92),
   (block031, 194),
   (block032, 136),
   (block033, 18),
   (block034, 186),
   (block035, 89),
   (block036, 52),
   (block037, 108),
   (block038, 178)]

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
   block012_count,
   block013_count,
   block014_count,
   block015_count,
   block016_count,
   block017_count,
   block018_count,
   block019_count,
   block020_count,
   block021_count,
   block022_count,
   block023_count,
   block024_count,
   block025_count,
   block026_count,
   block027_count,
   block028_count,
   block029_count,
   block030_count,
   block031_count,
   block032_count,
   block033_count,
   block034_count,
   block035_count,
   block036_count,
   block037_count,
   block038_count, True.intro⟩

private theorem normalized : countGaps (prefixTable ++ suffixTable) 1 0 16 = 4342 :=
  assemble prefixTable suffixTable 8 4294967296 plan 4342 rfl rfl prefix_eq plan_checked rfl

theorem exact_2_7 : count 2 7 = 60788 :=
  (MapFoldingTranspose.count_transpose 2 7).trans
    (count_from_table 7 2 (by decide) (by decide) (prefixTable ++ suffixTable) 4342 60788 table_eq normalized rfl)

theorem upper_2_7 : UpperBound 2 7 60788 := Nat.le_of_eq exact_2_7

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
