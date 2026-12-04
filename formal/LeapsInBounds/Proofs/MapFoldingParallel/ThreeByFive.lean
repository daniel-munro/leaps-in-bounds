module

public import LeapsInBounds.Proofs.MapFoldingTranspose
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block001
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block002
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block003
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block004
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block005
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block006
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block007
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block008
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block009
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block010
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block011
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block012
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block013
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block014
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block015
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block016
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block017
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block018
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block019
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block020
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block021
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block022
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block023
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block024
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block025
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block026
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block027
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block028
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block029
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block030
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block031
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block032
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block033
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block034
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block035
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block036
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block037
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block038
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block039
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block040
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block041
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block042
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block043
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block044
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block045
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block046
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block047
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block048
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block049
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block050
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block051
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block052
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block053
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block054
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block055
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Block056

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

open Folding MapFoldingIntervals MapFoldingMasks

private def plan : List (List ℕ × ℕ) :=
  [(block001, 288),
   (block002, 257),
   (block003, 272),
   (block004, 253),
   (block005, 225),
   (block006, 214),
   (block007, 245),
   (block008, 235),
   (block009, 273),
   (block010, 226),
   (block011, 187),
   (block012, 229),
   (block013, 238),
   (block014, 207),
   (block015, 251),
   (block016, 228),
   (block017, 243),
   (block018, 261),
   (block019, 220),
   (block020, 197),
   (block021, 239),
   (block022, 265),
   (block023, 231),
   (block024, 241),
   (block025, 245),
   (block026, 218),
   (block027, 264),
   (block028, 294),
   (block029, 255),
   (block030, 251),
   (block031, 213),
   (block032, 249),
   (block033, 235),
   (block034, 248),
   (block035, 241),
   (block036, 246),
   (block037, 209),
   (block038, 238),
   (block039, 233),
   (block040, 246),
   (block041, 241),
   (block042, 255),
   (block043, 202),
   (block044, 215),
   (block045, 260),
   (block046, 200),
   (block047, 219),
   (block048, 258),
   (block049, 216),
   (block050, 252),
   (block051, 213),
   (block052, 234),
   (block053, 238),
   (block054, 278),
   (block055, 309),
   (block056, 216)]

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
   block038_count,
   block039_count,
   block040_count,
   block041_count,
   block042_count,
   block043_count,
   block044_count,
   block045_count,
   block046_count,
   block047_count,
   block048_count,
   block049_count,
   block050_count,
   block051_count,
   block052_count,
   block053_count,
   block054_count,
   block055_count,
   block056_count, True.intro⟩

private theorem normalized : countGaps (prefixTable ++ suffixTable) 1 0 16 = 13416 :=
  assembleMasked prefixTable suffixTable 10 1099511627776 plan 13416
    rfl rfl prefix_eq plan_checked rfl

theorem exact_3_5 : count 3 5 = 201240 :=
  (MapFoldingTranspose.count_transpose 3 5).trans
    (count_from_table 5 3 (by decide) (by decide) (prefixTable ++ suffixTable)
    13416 201240 table_eq normalized rfl)

theorem upper_3_5 : UpperBound 3 5 201240 := Nat.le_of_eq exact_3_5

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
