module

public import LeapsInBounds.Statements.LineArrangement
import all LeapsInBounds.Proofs.AffineLineSweep
import all LeapsInBounds.Proofs.AffineSweepSlots
import all LeapsInBounds.Proofs.AffineSweepRecovery
import all LeapsInBounds.Proofs.AffineSweepStart
import all LeapsInBounds.Proofs.AffineSweepPacking
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# A factorial upper bound for affine line arrangements

Manas Agarwal with OpenAI Codex.
-/

noncomputable section
namespace LeapsInBounds.Proofs.SweepSlots
open Finset LeapsInBounds.LineArrangement LeapsInBounds.Proofs.AffineLineSweep

set_option maxHeartbeats 1200000

variable {n m B : ℕ}

/-- The number of possible packed words, divided by the number of ways
to label their second coordinates, is an upper bound on the number of types. -/
public theorem factorial_upper
    (hr : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = m)
    (hB : Nat.factorial m * (2^(m-1) * 2) <
      (B+1) * ∏ i : Fin n, Nat.factorial (n-1-i.val)) : UpperBound n B := by
  classical
  let e : Fin m ≃ Pair n := (Fintype.equivFinOfCardEq hr).symm
  intro A _
  choose g hg hyp using fun i => positive_model (A i)
  obtain ⟨⟨i,u⟩,⟨j,v⟩,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun z : Fin (B+1) × Moves n => packed e (g z.1) z.2) (by
        rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_prod,
          Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,
          Fintype.card_fin,moves_card]
        exact hB)
  have hij : i ≠ j := by
    rintro rfl
    exact ne (Prod.ext rfl (different e (g i) eq))
  have he := restores e (unpack e (hyp i) (hyp j) eq)
  exact ⟨i,j,hij,equivalent (hg i) (hg j)
    (Set.Subset.antisymm (same_patterns _ _ he) (same_patterns _ _ he.symm))⟩

public theorem upper_packed_10 :
    UpperBound 10 2293724972960534000184190045860235783333478400000 := by
  apply factorial_upper (m := 45) (by decide)
  norm_num [Fin.prod_univ_succ, Nat.factorial]

public theorem upper_packed_11 :
    UpperBound 11 68698478205909901513710520401778339024755042820175167488000000 := by
  apply factorial_upper (m := 55) (by decide)
  norm_num [Fin.prod_univ_succ, Nat.factorial]

public theorem upper_packed_12 :
    UpperBound 12 151117524070708059011771824618124052682932024849615478241349081269010432000000 := by
  apply factorial_upper (m := 66) (by decide)
  norm_num [Fin.prod_univ_succ, Nat.factorial]


end LeapsInBounds.Proofs.SweepSlots
