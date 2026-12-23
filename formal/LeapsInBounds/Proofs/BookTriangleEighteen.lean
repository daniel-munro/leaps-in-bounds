module

public import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookTriangle

/-!
# A triangle versus a book of eighteen pages

`BookTriangle.triangle_book` proves `R(B₁, Bₙ) ≤ 2n + 3` for every `n ≥ 2`
(Rousseau and Sheehan, 1978). This file specializes it to `n = 18`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookTriangleEighteen

open LeapsInBounds.BookRamsey

/-- The upper bound `R(B₁, B₁₈) ≤ 39`. -/
theorem upper : UpperBound 1 18 39 := BookTriangle.triangle_book 18 (by decide)

end LeapsInBounds.Proofs.BookTriangleEighteen
