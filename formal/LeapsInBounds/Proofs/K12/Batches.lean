module

public import Init.Data.List.Pairwise

@[expose] public section

namespace LeapsInBounds.KissingNumber.FixedRows

/-- Check every pair whose first member lies in this consecutive batch. -/
def batch {α : Type} (fits : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | x :: xs, later => xs.all (fits x) && later.all (fits x) && batch fits xs later

theorem batch_sound {α : Type} (fits : α → α → Bool) (xs later : List α)
    (checked : batch fits xs later = true)
    (tail : later.Pairwise (fun a b => fits a b = true)) :
    (xs ++ later).Pairwise (fun a b => fits a b = true) := by
  induction xs with
  | nil => simpa
  | cons x xs ih =>
    simp only [batch, Bool.and_eq_true, List.all_eq_true] at checked
    rcases checked with ⟨⟨withinBatch, afterBatch⟩, rest⟩
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih rest⟩
    intro y hy
    rcases List.mem_append.mp hy with ours | theirs
    · exact withinBatch y ours
    · exact afterBatch y theirs

end LeapsInBounds.KissingNumber.FixedRows
