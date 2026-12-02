import LeapsInBounds.Statements.CapSet
import LeapsInBounds.Proofs.CapSetExact.Counting
import LeapsInBounds.Proofs.CapSetExact.FourBound

/-!
# Exact cap-set upper bounds in dimensions 2, 3 and 4

Proves `r(2) ≤ 4`, `r(3) ≤ 9` (Bose, 1947) and `r(4) ≤ 20` (Pellegrino, 1970)
against `LeapsInBounds.CapSet.UpperBound`:
- Dimension 2: exhaustive kernel check of all 512 bit masks of `𝔽₃²`.
- Dimension 3: double counting ordered pairs across the 13 parallel plane
  families of `𝔽₃³`.
- Dimension 4: forcing a 9-cap hyperplane slice, mapping it to the standard
  paraboloid by affine equivalence, and checking the residual two-layer cases
  in Lean's kernel.
-/

namespace LeapsInBounds.Proofs.CapSetExact
open LeapsInBounds.CapSet

theorem upper_2 : UpperBound 2 4 := Internal.upperTwo
theorem upper_3 : UpperBound 3 9 := Internal.upperThree
theorem upper_4 : UpperBound 4 20 := Internal.Four.upperFour

end LeapsInBounds.Proofs.CapSetExact
