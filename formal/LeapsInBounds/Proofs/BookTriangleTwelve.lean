module

public import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookTriangle

/-!
# A triangle versus a book of twelve pages

`BookTriangle.triangle_book` proves `R(B₁, Bₙ) ≤ 2n + 3` for every `n ≥ 2`
(Rousseau and Sheehan, 1978). This file specializes it to `n = 12`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookTriangleTwelve

open LeapsInBounds.BookRamsey

/-- The upper bound `R(B₁, B₁₂) ≤ 27`. -/
theorem upper : UpperBound 1 12 27 := BookTriangle.triangle_book 12 (by decide)

end LeapsInBounds.Proofs.BookTriangleTwelve
