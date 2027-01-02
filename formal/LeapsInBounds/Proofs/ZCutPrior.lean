module

public import LeapsInBounds.Proofs.ZEdgePrior
import all LeapsInBounds.Proofs.ZarankiewiczUpperDGH
import Mathlib.Tactic.IntervalCases

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cut
open LeapsInBounds.Proofs.ZarankiewiczUpperDGH
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

public theorem base55 : RBound 10 8 3 4 55 := dpCap_10_8_3_4_55
public theorem base61 : RBound 10 9 3 4 61 := dpCap_10_9_3_4_61

public theorem base86 : RBound 12 10 4 4 86 := dpCap_12_10_4_4_86

@[expose] public def row16 (d : ℕ) : ℕ := ([0,16,32,48,64,80,96,112,120,122,126,131,140,150,161,172,192,210] : List ℕ).getD d 0

public theorem prior16 (d : ℕ) (hd : d ≤ 17) : RBound 16 d 4 5 (row16 d) := by
  interval_cases d
  · exact upperBoundAsym_trivial 16 0 4 5
  · exact upperBoundAsym_trivial 16 1 4 5
  · exact upperBoundAsym_trivial 16 2 4 5
  · exact upperBoundAsym_trivial 16 3 4 5
  · exact upperBoundAsym_trivial 16 4 4 5
  · exact upperBoundAsym_trivial 16 5 4 5
  · exact upperBoundAsym_trivial 16 6 4 5
  · exact upperBoundAsym_trivial 16 7 4 5
  · exact degreeWeaken (upperBoundAsym_romanBest 16 8 4 5) (by decide)
  · exact degreeWeaken (upperBoundAsym_romanBest 16 9 4 5) (by decide)
  · exact degreeWeaken (upperBoundAsym_romanBest 16 10 4 5) (by decide)
  · exact degreeWeaken (upperBoundAsym_row_del (by decide)
      (upperBoundAsym_transpose (degreeOld 47 (u:=123) rfl))) (by decide)
  · exact degreeWeaken (upperBoundAsym_row_del (by decide)
      (upperBoundAsym_transpose (degreeOld 46 (u:=132) rfl))) (by decide)
  · exact dpCap_16_13_4_5_150
  · exact upperBoundAsym_transpose (degreeOld 13 (u:=161) rfl)
  · exact upperBoundAsym_transpose (upperBoundAsym_row_del (by decide) (degreeOld 13 (u:=161) rfl))
  · exact degreeWeaken (upperBoundAsym_romanBest 16 16 4 5) (by decide)
  · exact degreeWeaken (upperBoundAsym_romanBest 16 17 4 5) (by decide)

end LeapsInBounds.Proofs.EdgeNeighborhood.Cut
