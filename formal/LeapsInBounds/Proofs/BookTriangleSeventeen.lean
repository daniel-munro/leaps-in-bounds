module

public import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookTriangle

/-!
# A triangle versus a book of seventeen pages

`BookTriangle.triangle_book` proves `R(B₁, Bₙ) ≤ 2n + 3` for every `n ≥ 2`
(Rousseau and Sheehan, 1978). This file specializes it to `n = 17`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookTriangleSeventeen

open LeapsInBounds.BookRamsey

/-- The upper bound `R(B₁, B₁₇) ≤ 37`. -/
theorem upper : UpperBound 1 17 37 := BookTriangle.triangle_book 17 (by decide)

end LeapsInBounds.Proofs.BookTriangleSeventeen
