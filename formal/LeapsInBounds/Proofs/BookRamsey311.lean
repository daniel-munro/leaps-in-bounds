module

public import LeapsInBounds.Proofs.BookRamseyWeighted

@[expose] public section

/-!
# The upper bound R(B₃, B₁₁) ≤ 29

An instance of the weighted red-triangle criterion (`BookRamseyWeighted.no_avoiding`): `N = 29`, red page cap
`r = 2`, blue page cap `b = 10`, reference degree `k = 13`, minimum triangle weight `w0 = 5`, budget multiplier
`p = 5`. The technique is that of tre1d's proofs of `R(B_4, B_9) ≤ 27` and `R(B_3, B_9) ≤ 25`
(leaps-in-bounds pull requests 220 and 223).
-/

namespace LeapsInBounds.Proofs.BookRamsey311

open LeapsInBounds.Proofs.BookRamseyWeighted

/-- Every red-blue colouring of the complete graph on 29 vertices contains a red three-page book or a blue
eleven-page book. -/
theorem book_ramsey_3_11_upper : LeapsInBounds.BookRamsey.UpperBound 3 11 29 := by
  refine upperBound_of_no_avoiding (r := 2) (b := 10) (by norm_num) (by norm_num)
    (no_avoiding 2 10 13 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_)
  intro d hd
  unfold beta
  norm_num
  rcases le_or_gt 13 d with h | h
  · rw [max_eq_left (by omega)]
    nlinarith [sq_nonneg (d - 13), sq_nonneg d]
  · rw [max_eq_right (by omega)]
    interval_cases d <;> norm_num

end LeapsInBounds.Proofs.BookRamsey311
