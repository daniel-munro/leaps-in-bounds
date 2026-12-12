module

public import LeapsInBounds.Proofs.C16.Cells
public import LeapsInBounds.Proofs.C16.Cover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sixteen unit disks in a square

The sharp value 8 was proved by Wengerodt (1983). Here a hypothetical
smaller packing is scaled to a square of side 3000 with all distances
strictly greater than 1000. Each of twenty rectangular cells can hold
at most one center. Every choice of four empty cells leaves a forbidden
pattern of occupied cells. The interval proofs use only integer gap
bounds, seven binary splits, and a maximum-span lemma for a local grid.
-/

namespace LeapsInBounds.Proofs.CircleInSquareSixteen
open LeapsInBounds.CircleInSquare C16

public theorem lower : RadicalLowerBound 16 [(8,1)] 1 := by
  intro s c pack
  have limits (i : Fin 16) := CircleInSquareBasic.center_bounds (pack.2.1 i)
  have sep (i j : Fin 16) (hij : i ≠ j) := CircleInSquareBasic.four_le_dist_sq pack hij
  have width : 0 < s - 2 := by
    by_contra! h
    have d := sep 0 1 (by decide)
    have a := limits 0
    have b := limits 1
    rw [show c 0 0 - c 1 0 = 0 by linarith,show c 0 1 - c 1 1 = 0 by linarith] at d
    norm_num at d
  change radical [(8,1)] 1 ≤ s
  norm_num [radical]
  by_contra! h
  let k := 3000 / (s - 2)
  have k1 : 500 < k := (lt_div_iff₀ width).2 (by linarith)
  have kp : 0 < k := by linarith
  have endpt : k * (s-2) = 3000 := div_mul_cancel₀ _ (ne_of_gt width)
  let p : Fin 16 → Point := fun i => (k * (c i 0 - 1), k * (c i 1 - 1))
  have side (x : ℝ) (l : 1 ≤ x) (u : x ≤ s - 1) : 0 ≤ k*(x-1) ∧ k*(x-1) ≤ 3000 := by
    exact ⟨mul_nonneg kp.le (sub_nonneg.mpr l),
      (mul_le_mul_of_nonneg_left (show x-1 ≤ s-2 by linarith) kp.le).trans endpt.le⟩
  have box (i : Fin 16) : Inside (p i) := by
    obtain ⟨a,b,d,e⟩ := limits i
    exact ⟨(side _ a b).1,(side _ a b).2,side _ d e⟩
  have far (i j : Fin 16) (hij : i ≠ j) : Far (p i) (p j) := by
    have more : 1000000 < k^2*4 := by nlinarith
    have cmp := mul_le_mul_of_nonneg_left (sep i j hij) (sq_nonneg k)
    unfold Far
    dsimp [p]
    exact (more.trans_le cmp).trans_eq (by ring)
  obtain ⟨occupied,q,sub,card,valid⟩ := cells_exist p box far
  exact no_cells occupied q sub card valid

end LeapsInBounds.Proofs.CircleInSquareSixteen
