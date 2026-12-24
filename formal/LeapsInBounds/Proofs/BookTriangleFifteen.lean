module

public import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookTriangle

/-!
# A triangle versus a book of fifteen pages

`BookTriangle.triangle_book` proves `R(B₁, Bₙ) ≤ 2n + 3` for every `n ≥ 2`
(Rousseau and Sheehan, 1978). This file specializes it to `n = 15`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookTriangleFifteen

open LeapsInBounds.BookRamsey

/-- The upper bound `R(B₁, B₁₅) ≤ 33`. -/
theorem upper : UpperBound 1 15 33 := BookTriangle.triangle_book 15 (by decide)

end LeapsInBounds.Proofs.BookTriangleFifteen
