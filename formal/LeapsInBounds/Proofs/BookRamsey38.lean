module

public import LeapsInBounds.Proofs.BookRamseyWeighted

@[expose] public section

/-!
# The upper bound R(B₃, B₈) ≤ 23

An instance of the weighted red-triangle criterion (`BookRamseyWeighted.no_avoiding`): `N = 23`, red page cap
`r = 2`, blue page cap `b = 7`, reference degree `k = 10`, minimum triangle weight `w0 = 2`, budget multiplier
`p = 12`. The technique is that of tre1d's proofs of `R(B_4, B_9) ≤ 27` and `R(B_3, B_9) ≤ 25`
(leaps-in-bounds pull requests 220 and 223).
-/

namespace LeapsInBounds.Proofs.BookRamsey38

open LeapsInBounds.Proofs.BookRamseyWeighted

/-- Every red-blue colouring of the complete graph on 23 vertices contains a red three-page book or a blue
eight-page book. -/
theorem book_ramsey_3_8_upper : LeapsInBounds.BookRamsey.UpperBound 3 8 23 := by
  refine upperBound_of_no_avoiding (r := 2) (b := 7) (by norm_num) (by norm_num)
    (no_avoiding 2 7 10 2 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_)
  intro d hd
  unfold beta
  norm_num
  rcases le_or_gt 10 d with h | h
  · rw [max_eq_left (by omega)]
    nlinarith [sq_nonneg (d - 10), sq_nonneg d]
  · rw [max_eq_right (by omega)]
    interval_cases d <;> norm_num

end LeapsInBounds.Proofs.BookRamsey38
