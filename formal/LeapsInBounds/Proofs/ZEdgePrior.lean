module

public import LeapsInBounds.Statements.Zarankiewicz
import all LeapsInBounds.Proofs.ZarankiewiczUpperDGH
import Mathlib.Tactic.IntervalCases

/-!
Two square upper bounds from the existing formal rectangular estimates
and the neighborhood inequality of the Leaps in Bounds DGH formalization.
The linear coefficients below also give small rectangular inputs for
the four-cycle argument. No published upper bound is imported as an axiom.
-/
namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz LeapsInBounds.Proofs.ZarankiewiczUpperDGH
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

@[expose] public def RBound (m n s t b : ℕ) : Prop :=
  ∀ M : Fin m → Fin n → Bool, (¬ ∃ A : Finset (Fin m), ∃ B : Finset (Fin n),
    A.card = s ∧ B.card = t ∧ ∀ i ∈ A, ∀ j ∈ B, M i j = true) →
    (univ.filter fun p : Fin m × Fin n => M p.1 p.2 = true).card ≤ b

public theorem small_pair : RBound 10 7 2 4 43 := dpCap_10_7_2_4_43

public theorem small_row (d : ℕ) (h : 8 ≤ d) (h' : d ≤ 12) :
    RBound 11 d 3 4 ([60,67,72,79,86].getD (d-8) 0) := by
  have t : UpperBoundAsym 11 11 3 4 79 :=
    degreeWeaken (upperBoundAsym_row_del (by decide) (degreeOld 32 (u:=72) rfl)) (by decide)
  interval_cases d
  · exact upperBoundAsym_row_del (by decide) dpCap_10_8_3_4_55
  · exact upperBoundAsym_row_del (by decide) dpCap_10_9_3_4_61
  · exact degreeWeaken (upperBoundAsym_row_del (by decide) (degreeOld 136 (u:=66) rfl)) (by decide)
  · exact t
  · exact upperBoundAsym_transpose (upperBoundAsym_row_del (by decide) (upperBoundAsym_transpose t))

public theorem eleven : UpperBound 11 4 86 := by
  let L := fun d => ([0,10,20,30,40,49,49,51,55,61,69,79] : List ℕ).getD d 0
  have hL : ∀ d, d ≤ 11 → UpperBoundAsym 10 d 3 4 (L d) := by
    intro d hd
    interval_cases d
    · exact upperBoundAsym_trivial 10 0 3 4
    · exact upperBoundAsym_trivial 10 1 3 4
    · exact upperBoundAsym_trivial 10 2 3 4
    · exact upperBoundAsym_trivial 10 3 3 4
    · exact upperBoundAsym_trivial 10 4 3 4
    · exact dpCap_10_5_3_4_49
    · exact dpCap_10_6_3_4_49
    · exact dpCap_10_7_3_4_51
    · exact dpCap_10_8_3_4_55
    · exact dpCap_10_9_3_4_61
    · exact dpCap_10_10_3_4_69
    · exact dpCap_10_11_3_4_79
  apply upperBound_of_asym
  apply upperBoundAsym_neighSq (by decide) L hL 10 (-79) 1 0 (by decide) (by decide) (by decide)
  · intro d hd
    interval_cases d <;> decide
  · decide

public theorem seventeen : UpperBound 17 5 213 := by
  let L := fun d => ([0,16,32,48,64,80,96,112,120,122,126,131,140,150,161,172,192,210] : List ℕ).getD d 0
  have hL : ∀ d, d ≤ 17 → UpperBoundAsym 16 d 4 5 (L d) := by
    intro d hd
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
  apply upperBound_of_asym
  apply upperBoundAsym_neighSq (by decide) L hL 14 (-176) 1 0 (by decide) (by decide) (by decide)
  · intro d hd
    interval_cases d <;> decide
  · decide

#print axioms eleven
#print axioms seventeen

end LeapsInBounds.Proofs.EdgeNeighborhood
