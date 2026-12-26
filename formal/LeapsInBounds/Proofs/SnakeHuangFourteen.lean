module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.SnakeHuang

/-!
# Snakes in the 14-cube

`SnakeHuang.upper` proves that every snake in `Q_(n+1)` has length at most
`2^n - 1` for `n ≥ 4` (Taylor 2026, §5, from Huang's sensitivity theorem).
This file specializes it to `n = 13`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.SnakeHuangFourteen

open LeapsInBounds.SnakeInTheBox

/-- Every snake in `Q_14` has length at most `8191`. -/
theorem upper : UpperBound 14 8191 := SnakeHuang.upper 13 (by decide)

end LeapsInBounds.Proofs.SnakeHuangFourteen
