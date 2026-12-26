module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.SnakeHuang

/-!
# Snakes in the 15-cube

`SnakeHuang.upper` proves that every snake in `Q_(n+1)` has length at most
`2^n - 1` for `n ≥ 4` (Taylor 2026, §5, from Huang's sensitivity theorem).
This file specializes it to `n = 14`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.SnakeHuangFifteen

open LeapsInBounds.SnakeInTheBox

/-- Every snake in `Q_15` has length at most `16383`. -/
theorem upper : UpperBound 15 16383 := SnakeHuang.upper 14 (by decide)

end LeapsInBounds.Proofs.SnakeHuangFifteen
