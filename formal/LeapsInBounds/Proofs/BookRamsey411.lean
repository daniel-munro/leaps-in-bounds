module

public import LeapsInBounds.Proofs.BookRamseyWeighted

@[expose] public section

/-!
# The upper bound R(B₄, B₁₁) ≤ 31

An instance of the weighted red-triangle criterion (`BookRamseyWeighted.no_avoiding`): `N = 31`, red page cap
`r = 3`, blue page cap `b = 10`, reference degree `k = 14`, minimum triangle weight `w0 = 4`, budget multiplier
`p = 10`. The technique is that of tre1d's proofs of `R(B_4, B_9) ≤ 27` and `R(B_3, B_9) ≤ 25`
(leaps-in-bounds pull requests 220 and 223).
-/

namespace LeapsInBounds.Proofs.BookRamsey411

open LeapsInBounds.Proofs.BookRamseyWeighted

/-- Every red-blue colouring of the complete graph on 31 vertices contains a red four-page book or a blue
eleven-page book. -/
theorem book_ramsey_4_11_upper : LeapsInBounds.BookRamsey.UpperBound 4 11 31 := by
  refine upperBound_of_no_avoiding (r := 3) (b := 10) (by norm_num) (by norm_num)
    (no_avoiding 3 10 14 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_)
  intro d hd
  unfold beta
  norm_num
  rcases le_or_gt 14 d with h | h
  · rw [max_eq_left (by omega)]
    nlinarith [sq_nonneg (d - 14), sq_nonneg d]
  · rw [max_eq_right (by omega)]
    interval_cases d <;> norm_num

end LeapsInBounds.Proofs.BookRamsey411
