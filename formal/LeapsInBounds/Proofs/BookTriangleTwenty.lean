module

public import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookTriangle

/-!
# A triangle versus a book of twenty pages

`BookTriangle.triangle_book` proves `R(B₁, Bₙ) ≤ 2n + 3` for every `n ≥ 2`
(Rousseau and Sheehan, 1978). This file specializes it to `n = 20`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookTriangleTwenty

open LeapsInBounds.BookRamsey

/-- The upper bound `R(B₁, B₂₀) ≤ 43`. -/
theorem upper : UpperBound 1 20 43 := BookTriangle.triangle_book 20 (by decide)

end LeapsInBounds.Proofs.BookTriangleTwenty
