module

public import LeapsInBounds.Proofs.BookRamseyWeighted

@[expose] public section

/-!
# The upper bound R(B₃, B₁₀) ≤ 27

An instance of the weighted red-triangle criterion (`BookRamseyWeighted.no_avoiding`): `N = 27`, red page cap
`r = 2`, blue page cap `b = 9`, reference degree `k = 12`, minimum triangle weight `w0 = 4`, budget multiplier
`p = 4`. The technique is that of tre1d's proofs of `R(B_4, B_9) ≤ 27` and `R(B_3, B_9) ≤ 25`
(leaps-in-bounds pull requests 220 and 223).
-/

namespace LeapsInBounds.Proofs.BookRamsey310

open LeapsInBounds.Proofs.BookRamseyWeighted

/-- Every red-blue colouring of the complete graph on 27 vertices contains a red three-page book or a blue
ten-page book. -/
theorem book_ramsey_3_10_upper : LeapsInBounds.BookRamsey.UpperBound 3 10 27 := by
  refine upperBound_of_no_avoiding (r := 2) (b := 9) (by norm_num) (by norm_num)
    (no_avoiding 2 9 12 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_)
  intro d hd
  unfold beta
  norm_num
  rcases le_or_gt 12 d with h | h
  · rw [max_eq_left (by omega)]
    nlinarith [sq_nonneg (d - 12), sq_nonneg d]
  · rw [max_eq_right (by omega)]
    interval_cases d <;> norm_num

end LeapsInBounds.Proofs.BookRamsey310
