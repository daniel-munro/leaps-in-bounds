import LeapsInBounds.Proofs.A21L45.Groups

namespace A21L45.Energy.C30
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem chooseKA (zkQ0 zkQ1 zaQ0 zaQ1 zaQ2 zaQ3 : ℤ)
    (_k : 0 ≤ zkQ0 ∧
      0 ≤ zkQ1 ∧
      zkQ0 * 1 + zkQ1 * 1 = 2 ∧
      zkQ0 * 1 + zkQ1 * 0 = 1)
    (_a : 0 ≤ zaQ0 ∧
      0 ≤ zaQ1 ∧
      0 ≤ zaQ2 ∧
      0 ≤ zaQ3 ∧
      zaQ0 * 1 + zaQ1 * 1 + zaQ2 * 1 + zaQ3 * 1 = 3 ∧
      zaQ0 * 0 + zaQ1 * 1 + zaQ2 * 0 + zaQ3 * 1 = 2 ∧
      zaQ0 * 0 + zaQ1 * 0 + zaQ2 * 1 + zaQ3 * 1 = 1)
    : (1 ≤ zkQ0 ∧ 1 ≤ zaQ3) ∨ (1 ≤ zkQ0 ∧ 1 ≤ zaQ2) := by
  omega

theorem chooseB0 (zbQ0 zbQ1 zbQ2 zbQ3 : ℤ)
    (_b : 0 ≤ zbQ0 ∧
      0 ≤ zbQ1 ∧
      0 ≤ zbQ2 ∧
      0 ≤ zbQ3 ∧
      zbQ0 * 1 + zbQ1 * 1 + zbQ2 * 1 + zbQ3 * 1 = 5 ∧
      zbQ0 * 0 + zbQ1 * 1 + zbQ2 * 0 + zbQ3 * 1 = 2 ∧
      zbQ0 * 2 + zbQ1 * 1 + zbQ2 * 3 + zbQ3 * 2 = 9)
    : (1 ≤ zbQ1 ∧ 1 ≤ zbQ3) ∨ (1 ≤ zbQ0 ∧ 1 ≤ zbQ2) := by
  omega

theorem chooseB1 (zbQ0 zbQ1 zbQ2 zbQ3 : ℤ)
    (_b : 0 ≤ zbQ0 ∧
      0 ≤ zbQ1 ∧
      0 ≤ zbQ2 ∧
      0 ≤ zbQ3 ∧
      zbQ0 * 1 + zbQ1 * 1 + zbQ2 * 1 + zbQ3 * 1 = 5 ∧
      zbQ0 * 0 + zbQ1 * 1 + zbQ2 * 0 + zbQ3 * 1 = 2 ∧
      zbQ0 * 2 + zbQ1 * 1 + zbQ2 * 3 + zbQ3 * 2 = 9)
    : (1 ≤ zbQ2) ∨ (1 ≤ zbQ1 ∧ 1 ≤ zbQ3) := by
  omega
end A21L45.Energy.C30
