module

public import LeapsInBounds.Statements.CoveringCode
import LeapsInBounds.Proofs.BinaryCoveringRadiusOne

/-!
# Radius-one binary coverings of length fifteen

`BinaryCoveringRadiusOne.sphere_covering` gives `2 ^ n ≤ |C| * (n + 1)` for
every radius-one binary covering `C` of length `n`. For `n = 15` the balls
have 16 words, so at least `2 ^ 15 / 16 = 2048` centers are needed. The
Hamming code of length 15 meets this bound (Hamming 1950).
-/

namespace LeapsInBounds.Proofs.BinaryCoveringFifteen

open LeapsInBounds.CoveringCode

/-- At least 2048 radius-one balls are needed to cover the binary 15-cube. -/
public theorem lower : LowerBound 2 15 1 2048 := by
  intro C hC
  have h := BinaryCoveringRadiusOne.sphere_covering C hC
  omega

end LeapsInBounds.Proofs.BinaryCoveringFifteen
