import LeapsInBounds.Proofs.A21L45.Groups

namespace A21L45.Energy.C21
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem chooseKA (zkQ0 zkQ1 zaQ0 zaQ1 : ℤ)
    (_k : 0 ≤ zkQ0 ∧
      0 ≤ zkQ1 ∧
      zkQ0 * 1 + zkQ1 * 1 = 2 ∧
      zkQ0 * 0 + zkQ1 * 1 = 1)
    (_a : 0 ≤ zaQ0 ∧
      0 ≤ zaQ1 ∧
      zaQ0 * 1 + zaQ1 * 1 = 2 ∧
      zaQ0 * 0 + zaQ1 * 1 = 1)
    : (1 ≤ zkQ0 ∧ 1 ≤ zaQ0) := by
  omega

theorem chooseB0 (zbQ0 zbQ1 zbQ2 zbQ3 zbQ4 zbQ5 zbQ6 zbQ7 : ℤ)
    (_b : 0 ≤ zbQ0 ∧
      0 ≤ zbQ1 ∧
      0 ≤ zbQ2 ∧
      0 ≤ zbQ3 ∧
      0 ≤ zbQ4 ∧
      0 ≤ zbQ5 ∧
      0 ≤ zbQ6 ∧
      0 ≤ zbQ7 ∧
      zbQ0 * 1 + zbQ1 * 1 + zbQ2 * 1 + zbQ3 * 1 + zbQ4 * 1 + zbQ5 * 1 + zbQ6 * 1 + zbQ7 * 1 = 6 ∧
      zbQ0 * 3 + zbQ1 * 2 + zbQ2 * 2 + zbQ3 * 1 + zbQ4 * 3 + zbQ5 * 3 + zbQ6 * 2 + zbQ7 * 2 = 12 ∧
      zbQ0 * 0 + zbQ1 * 0 + zbQ2 * 1 + zbQ3 * 1 + zbQ4 * 0 + zbQ5 * 1 + zbQ6 * 1 + zbQ7 * 1 = 5 ∧
      zbQ0 * 3 + zbQ1 * 3 + zbQ2 * 3 + zbQ3 * 3 + zbQ4 * 2 + zbQ5 * 2 + zbQ6 * 2 + zbQ7 * 2 = 15 ∧
      zbQ0 * 2 + zbQ1 * 2 + zbQ2 * 1 + zbQ3 * 1 + zbQ4 * 2 + zbQ5 * 2 + zbQ6 * 2 + zbQ7 * 1 = 8)
    : (2 ≤ zbQ3) ∨ (1 ≤ zbQ0 ∧ 1 ≤ zbQ2) ∨ (1 ≤ zbQ1 ∧ 1 ≤ zbQ3) ∨ (1 ≤ zbQ1 ∧ 2 ≤ zbQ2) ∨ (2 ≤ zbQ2 ∧ 1 ≤ zbQ3) := by
  omega
end A21L45.Energy.C21
