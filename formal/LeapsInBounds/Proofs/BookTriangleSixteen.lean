module

public import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookTriangle

/-!
# A triangle versus a book of sixteen pages

`BookTriangle.triangle_book` proves `R(B₁, Bₙ) ≤ 2n + 3` for every `n ≥ 2`
(Rousseau and Sheehan, 1978). This file specializes it to `n = 16`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookTriangleSixteen

open LeapsInBounds.BookRamsey

/-- The upper bound `R(B₁, B₁₆) ≤ 35`. -/
theorem upper : UpperBound 1 16 35 := BookTriangle.triangle_book 16 (by decide)

end LeapsInBounds.Proofs.BookTriangleSixteen
