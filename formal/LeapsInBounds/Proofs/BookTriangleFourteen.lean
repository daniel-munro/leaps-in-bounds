module

public import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookTriangle

/-!
# A triangle versus a book of fourteen pages

`BookTriangle.triangle_book` proves `R(B₁, Bₙ) ≤ 2n + 3` for every `n ≥ 2`
(Rousseau and Sheehan, 1978). This file specializes it to `n = 14`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookTriangleFourteen

open LeapsInBounds.BookRamsey

/-- The upper bound `R(B₁, B₁₄) ≤ 31`. -/
theorem upper : UpperBound 1 14 31 := BookTriangle.triangle_book 14 (by decide)

end LeapsInBounds.Proofs.BookTriangleFourteen
