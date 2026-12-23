module

public import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookTriangle

/-!
# A triangle versus a book of thirteen pages

`BookTriangle.triangle_book` proves `R(B₁, Bₙ) ≤ 2n + 3` for every `n ≥ 2`
(Rousseau and Sheehan, 1978). This file specializes it to `n = 13`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookTriangleThirteen

open LeapsInBounds.BookRamsey

/-- The upper bound `R(B₁, B₁₃) ≤ 29`. -/
theorem upper : UpperBound 1 13 29 := BookTriangle.triangle_book 13 (by decide)

end LeapsInBounds.Proofs.BookTriangleThirteen
