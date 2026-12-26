module

public import LeapsInBounds.Statements.CoveringCode
import LeapsInBounds.Proofs.QaryCoveringRadiusOne

/-!
# Radius-one quaternary coverings of length five

`QaryCoveringRadiusOne.sphere_covering` gives `qⁿ ≤ |C| (1 + n (q - 1))` for
every radius-one `q`-ary covering `C` of length `n`. For `q = 4` and `n = 5`
the balls have `1 + 5 · 3 = 16` words, so at least `4⁵ / 16 = 64` centers are
needed. The Hamming code of length 5 over GF(4) meets this bound.
-/

namespace LeapsInBounds.Proofs.QuaternaryCoveringFive

open LeapsInBounds.CoveringCode

/-- At least 64 radius-one balls are needed to cover `{0, 1, 2, 3}⁵`. -/
public theorem lower : LowerBound 4 5 1 64 := by
  intro C hC
  have h := QaryCoveringRadiusOne.sphere_covering C hC
  omega

end LeapsInBounds.Proofs.QuaternaryCoveringFive
