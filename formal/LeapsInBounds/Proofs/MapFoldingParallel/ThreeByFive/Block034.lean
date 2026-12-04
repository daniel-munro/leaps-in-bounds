module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block034 : List ℕ :=
  [211067230320, 279769929840, 107970119520, 176421160800, 245123860320, 95874726000,
   164577425520, 104464660320, 173167359840, 211872524400, 280575223920, 349026265200,
   486465153120, 623903057760, 156021168240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block034_count : totals block034 = 248 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
