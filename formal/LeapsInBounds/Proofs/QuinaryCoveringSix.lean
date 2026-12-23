module

public import LeapsInBounds.Statements.CoveringCode
import LeapsInBounds.Proofs.QaryCoveringRadiusOne

/-!
# Radius-one quinary coverings of length six

`QaryCoveringRadiusOne.sphere_covering` gives `qⁿ ≤ |C| (1 + n (q - 1))` for
every radius-one `q`-ary covering `C` of length `n`. For `q = 5` and `n = 6`
the balls have `1 + 6 · 4 = 25` words, so at least `5⁶ / 25 = 625` centers
are needed. The Hamming code of length 6 over GF(5) meets this bound.
-/

namespace LeapsInBounds.Proofs.QuinaryCoveringSix

open LeapsInBounds.CoveringCode

/-- At least 625 radius-one balls are needed to cover `{0, 1, 2, 3, 4}⁶`. -/
public theorem lower : LowerBound 5 6 1 625 := by
  intro C hC
  have h := QaryCoveringRadiusOne.sphere_covering C hC
  omega

end LeapsInBounds.Proofs.QuinaryCoveringSix
