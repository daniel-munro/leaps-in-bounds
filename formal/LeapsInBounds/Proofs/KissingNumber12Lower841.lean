module

public import LeapsInBounds.Proofs.K12.Geometry
import LeapsInBounds.Proofs.K12.Checks

public section

namespace LeapsInBounds.KissingNumber

open PackedKissing

private theorem from_rows (rows : List Row)
    (checked : rows.all valid = true)
    (separated : rows.Pairwise (fun a b => fits a b = true)) :
    LowerBound 12 rows.length := by
  let a (i : Fin rows.length) := rows[i.val]
  have hr (i : Fin rows.length) : valid (a i) = true :=
    List.all_eq_true.mp checked (a i) (List.getElem_mem i.isLt)
  apply of_integer_separation (fun i => coord (a i)) 99999995 (by decide)
  · intro i
    exact valid_norm (a i) (hr i)
  · intro i j hij
    change 2 * (∑ t, coord (a i) t * coord (a j) t) ≤ (bound : ℤ)
    have ordered (i j : Fin rows.length) (h : i < j) :=
      fits_dot (a i) (a j) (hr i) (hr j)
        (separated.rel_getElem_of_lt i.isLt j.isLt h)
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered i j h
    · simpa only [mul_comm] using ordered j i h

/-- Normalize the 841 integer directions obtained from the published
Takhanov–Assylbekov–Yun coordinates. All pair comparisons are kernel-checked. -/
theorem lower841 : LowerBound 12 841 := by
  rw [← FixedRows.count]
  exact from_rows FixedRows.tail0 FixedRows.lengths FixedRows.pairs0

end LeapsInBounds.KissingNumber
