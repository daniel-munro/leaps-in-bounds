module

public import LeapsInBounds.Statements.CoveringCode
import LeapsInBounds.Proofs.BinaryCoveringRadiusOne

/-!
# Radius-one binary coverings of length four

`BinaryCoveringRadiusOne.sphere_covering` gives `2 ^ n ≤ |C| * (n + 1)` for
every radius-one binary covering `C` of length `n`. For `n = 4` the balls
have 5 words, so at least `⌈2 ^ 4 / 5⌉ = 4` centers are needed (Taussky and
Todd 1948).
-/

namespace LeapsInBounds.Proofs.BinaryCoveringFour

open LeapsInBounds.CoveringCode

/-- At least four radius-one balls are needed to cover the binary 4-cube. -/
public theorem lower : LowerBound 2 4 1 4 := by
  intro C hC
  have h := BinaryCoveringRadiusOne.sphere_covering C hC
  omega

end LeapsInBounds.Proofs.BinaryCoveringFour
