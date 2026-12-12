module

public import LeapsInBounds.Proofs.C7.Cover
public import LeapsInBounds.Proofs.C7.Quadrants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Seven unit disks in a square

This proves the sharp lower bound recorded by Nurmela and Östergård (1999).
The centers of a hypothetical smaller packing scale to seven points in the
square of side 2 + √3 with every mutual distance strictly greater than two.

The four quadrants contain at most two points apiece. After reflection,
the bottom-left quadrant contains the singleton. Sorting each remaining
pair horizontally leaves eight choices for the vertical orders. Integer
interval bounds exclude seven choices directly and reduce the last to a
small neighborhood of the six constrained centers in the sharp packing.
A perturbation estimate on eight contacts handles that neighborhood.
-/

namespace LeapsInBounds.Proofs.CircleInSquareSeven
open LeapsInBounds.CircleInSquare C7

public theorem lower : RadicalLowerBound 7 [(4,1),(1,3)] 1 := by
  intro s c pack
  have limits (i : Fin 7) := CircleInSquareBasic.center_bounds (pack.2.1 i)
  have sep (i j : Fin 7) (hij : i ≠ j) := CircleInSquareBasic.four_le_dist_sq pack hij
  have width : 0 < s - 2 := by
    by_contra! h
    have d := sep 0 1 (by decide)
    have a := limits 0
    have b := limits 1
    rw [show c 0 0 - c 1 0 = 0 by linarith,show c 0 1 - c 1 1 = 0 by linarith] at d
    norm_num at d
  change radical [(4,1),(1,3)] 1 ≤ s
  norm_num [radical]
  by_contra! h
  have short : s - 2 < L := by unfold L; linarith
  let k := L / (s - 2)
  have k1 : 1 < k := (one_lt_div width).2 short
  have kp : 0 < k := by linarith
  have endpt : k * (s-2) = L := div_mul_cancel₀ _ (ne_of_gt width)
  let p : Fin 7 → Point := fun i => (k * (c i 0 - 1), k * (c i 1 - 1))
  have side (x : ℝ) (l : 1 ≤ x) (u : x ≤ s - 1) : 0 ≤ k*(x-1) ∧ k*(x-1) ≤ L := by
    exact ⟨mul_nonneg kp.le (sub_nonneg.mpr l),
      (mul_le_mul_of_nonneg_left (show x-1 ≤ s-2 by linarith) kp.le).trans endpt.le⟩
  have box (i : Fin 7) : Fits (p i) := by
    obtain ⟨a,b,d,e⟩ := limits i
    exact ⟨(side _ a b).1,(side _ a b).2,side _ d e⟩
  have far (i j : Fin 7) (hij : i ≠ j) : Far (p i) (p j) := by
    have more : 4 < k^2*4 := by nlinarith
    have cmp := mul_le_mul_of_nonneg_left (sep i j hij) (sq_nonneg k)
    unfold Far
    dsimp [p]
    exact (more.trans_le cmp).trans_eq (by ring)
  obtain ⟨q,hq⟩ := pattern_exists p box far
  exact no_pattern hq

end LeapsInBounds.Proofs.CircleInSquareSeven
