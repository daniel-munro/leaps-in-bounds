module

public import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookTriangle

/-!
# A triangle versus a book of nineteen pages

`BookTriangle.triangle_book` proves `R(B₁, Bₙ) ≤ 2n + 3` for every `n ≥ 2`
(Rousseau and Sheehan, 1978). This file specializes it to `n = 19`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookTriangleNineteen

open LeapsInBounds.BookRamsey

/-- The upper bound `R(B₁, B₁₉) ≤ 41`. -/
theorem upper : UpperBound 1 19 41 := BookTriangle.triangle_book 19 (by decide)

end LeapsInBounds.Proofs.BookTriangleNineteen
