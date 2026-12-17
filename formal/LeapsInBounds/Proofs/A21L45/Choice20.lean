import LeapsInBounds.Proofs.A21L45.Groups

namespace A21L45.Energy.C20
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem chooseKA (zkQ0 zkQ1 zkQ2 zkQ3 zaQ0 zaQ1 : ℤ)
    (_k : 0 ≤ zkQ0 ∧
      0 ≤ zkQ1 ∧
      0 ≤ zkQ2 ∧
      0 ≤ zkQ3 ∧
      zkQ0 * 1 + zkQ1 * 1 + zkQ2 * 1 + zkQ3 * 1 = 2 ∧
      zkQ0 * 0 + zkQ1 * 1 + zkQ2 * 1 + zkQ3 * 2 = 2 ∧
      zkQ0 * 1 + zkQ1 * 1 + zkQ2 * 0 + zkQ3 * 0 = 1)
    (_a : 0 ≤ zaQ0 ∧
      0 ≤ zaQ1 ∧
      zaQ0 * 1 + zaQ1 * 1 = 2 ∧
      zaQ0 * 1 + zaQ1 * 0 = 1)
    : (1 ≤ zkQ0 ∧ 1 ≤ zaQ0) ∨ (1 ≤ zkQ1 ∧ 1 ≤ zaQ0) := by
  omega

theorem chooseB0 (zbQ0 zbQ1 zbQ2 zbQ3 zbQ4 zbQ5 zbQ6 zbQ7 zbQ8 zbQ9 zbQ10 zbQ11 zbQ12 zbQ13 zbQ14 zbQ15 zbQ16 : ℤ)
    (_b : 0 ≤ zbQ0 ∧
      0 ≤ zbQ1 ∧
      0 ≤ zbQ2 ∧
      0 ≤ zbQ3 ∧
      0 ≤ zbQ4 ∧
      0 ≤ zbQ5 ∧
      0 ≤ zbQ6 ∧
      0 ≤ zbQ7 ∧
      0 ≤ zbQ8 ∧
      0 ≤ zbQ9 ∧
      0 ≤ zbQ10 ∧
      0 ≤ zbQ11 ∧
      0 ≤ zbQ12 ∧
      0 ≤ zbQ13 ∧
      0 ≤ zbQ14 ∧
      0 ≤ zbQ15 ∧
      0 ≤ zbQ16 ∧
      zbQ0 * 1 + zbQ1 * 1 + zbQ2 * 1 + zbQ3 * 1 + zbQ4 * 1 + zbQ5 * 1 + zbQ6 * 1 + zbQ7 * 1 + zbQ8 * 1 + zbQ9 * 1 + zbQ10 * 1 + zbQ11 * 1 + zbQ12 * 1 + zbQ13 * 1 + zbQ14 * 1 + zbQ15 * 1 + zbQ16 * 1 = 6 ∧
      zbQ0 * 0 + zbQ1 * 0 + zbQ2 * 0 + zbQ3 * 0 + zbQ4 * 0 + zbQ5 * 0 + zbQ6 * 0 + zbQ7 * 0 + zbQ8 * 0 + zbQ9 * 0 + zbQ10 * 0 + zbQ11 * 0 + zbQ12 * 1 + zbQ13 * 1 + zbQ14 * 1 + zbQ15 * 1 + zbQ16 * 1 = 2 ∧
      zbQ0 * 0 + zbQ1 * 0 + zbQ2 * 1 + zbQ3 * 0 + zbQ4 * 1 + zbQ5 * 0 + zbQ6 * 1 + zbQ7 * 0 + zbQ8 * 1 + zbQ9 * 1 + zbQ10 * 0 + zbQ11 * 1 + zbQ12 * 0 + zbQ13 * 0 + zbQ14 * 0 + zbQ15 * 0 + zbQ16 * 0 = 2 ∧
      zbQ0 * 2 + zbQ1 * 2 + zbQ2 * 1 + zbQ3 * 1 + zbQ4 * 2 + zbQ5 * 2 + zbQ6 * 2 + zbQ7 * 2 + zbQ8 * 1 + zbQ9 * 2 + zbQ10 * 2 + zbQ11 * 2 + zbQ12 * 2 + zbQ13 * 2 + zbQ14 * 1 + zbQ15 * 2 + zbQ16 * 2 = 10 ∧
      zbQ0 * 1 + zbQ1 * 0 + zbQ2 * 1 + zbQ3 * 1 + zbQ4 * 1 + zbQ5 * 1 + zbQ6 * 0 + zbQ7 * 0 + zbQ8 * 1 + zbQ9 * 1 + zbQ10 * 1 + zbQ11 * 1 + zbQ12 * 1 + zbQ13 * 0 + zbQ14 * 1 + zbQ15 * 1 + zbQ16 * 0 = 4 ∧
      zbQ0 * 0 + zbQ1 * 0 + zbQ2 * 0 + zbQ3 * 0 + zbQ4 * 1 + zbQ5 * 1 + zbQ6 * 1 + zbQ7 * 1 + zbQ8 * 1 + zbQ9 * 0 + zbQ10 * 0 + zbQ11 * 1 + zbQ12 * 0 + zbQ13 * 0 + zbQ14 * 0 + zbQ15 * 1 + zbQ16 * 1 = 3 ∧
      zbQ0 * 1 + zbQ1 * 1 + zbQ2 * 1 + zbQ3 * 1 + zbQ4 * 1 + zbQ5 * 1 + zbQ6 * 1 + zbQ7 * 1 + zbQ8 * 1 + zbQ9 * 0 + zbQ10 * 0 + zbQ11 * 0 + zbQ12 * 1 + zbQ13 * 1 + zbQ14 * 1 + zbQ15 * 1 + zbQ16 * 1 = 5)
    : (1 ≤ zbQ8) ∨ (1 ≤ zbQ3) ∨ (1 ≤ zbQ9) ∨ (1 ≤ zbQ13) ∨ (1 ≤ zbQ12) ∨ (1 ≤ zbQ6 ∧ 1 ≤ zbQ14) ∨ (1 ≤ zbQ11 ∧ 1 ≤ zbQ16) ∨ (1 ≤ zbQ1 ∧ 1 ≤ zbQ7) ∨ (2 ≤ zbQ2) ∨ (1 ≤ zbQ2 ∧ 1 ≤ zbQ4) := by
  obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,total,e9,e10,e3,e5,e2,e6⟩ := _b
  clear e6
  have a : zbQ2 + zbQ3 + zbQ8 + zbQ14 = 2 := by
    clear e9 e10 e5 e2; omega
  have f : zbQ1 + zbQ6 + zbQ7 + zbQ13 + zbQ16 = 2 := by
    clear e9 e10 e3 e2 a; omega
  clear e3 e5
  omega

theorem chooseB1 (zbQ0 zbQ1 zbQ2 zbQ3 zbQ4 zbQ5 zbQ6 zbQ7 zbQ8 zbQ9 zbQ10 zbQ11 zbQ12 zbQ13 zbQ14 zbQ15 zbQ16 : ℤ)
    (_b : 0 ≤ zbQ0 ∧
      0 ≤ zbQ1 ∧
      0 ≤ zbQ2 ∧
      0 ≤ zbQ3 ∧
      0 ≤ zbQ4 ∧
      0 ≤ zbQ5 ∧
      0 ≤ zbQ6 ∧
      0 ≤ zbQ7 ∧
      0 ≤ zbQ8 ∧
      0 ≤ zbQ9 ∧
      0 ≤ zbQ10 ∧
      0 ≤ zbQ11 ∧
      0 ≤ zbQ12 ∧
      0 ≤ zbQ13 ∧
      0 ≤ zbQ14 ∧
      0 ≤ zbQ15 ∧
      0 ≤ zbQ16 ∧
      zbQ0 * 1 + zbQ1 * 1 + zbQ2 * 1 + zbQ3 * 1 + zbQ4 * 1 + zbQ5 * 1 + zbQ6 * 1 + zbQ7 * 1 + zbQ8 * 1 + zbQ9 * 1 + zbQ10 * 1 + zbQ11 * 1 + zbQ12 * 1 + zbQ13 * 1 + zbQ14 * 1 + zbQ15 * 1 + zbQ16 * 1 = 6 ∧
      zbQ0 * 0 + zbQ1 * 0 + zbQ2 * 0 + zbQ3 * 0 + zbQ4 * 0 + zbQ5 * 0 + zbQ6 * 0 + zbQ7 * 0 + zbQ8 * 0 + zbQ9 * 0 + zbQ10 * 0 + zbQ11 * 0 + zbQ12 * 1 + zbQ13 * 1 + zbQ14 * 1 + zbQ15 * 1 + zbQ16 * 1 = 2 ∧
      zbQ0 * 0 + zbQ1 * 0 + zbQ2 * 1 + zbQ3 * 0 + zbQ4 * 1 + zbQ5 * 0 + zbQ6 * 1 + zbQ7 * 0 + zbQ8 * 1 + zbQ9 * 1 + zbQ10 * 0 + zbQ11 * 1 + zbQ12 * 0 + zbQ13 * 0 + zbQ14 * 0 + zbQ15 * 0 + zbQ16 * 0 = 2 ∧
      zbQ0 * 2 + zbQ1 * 2 + zbQ2 * 1 + zbQ3 * 1 + zbQ4 * 2 + zbQ5 * 2 + zbQ6 * 2 + zbQ7 * 2 + zbQ8 * 1 + zbQ9 * 2 + zbQ10 * 2 + zbQ11 * 2 + zbQ12 * 2 + zbQ13 * 2 + zbQ14 * 1 + zbQ15 * 2 + zbQ16 * 2 = 10 ∧
      zbQ0 * 1 + zbQ1 * 0 + zbQ2 * 1 + zbQ3 * 1 + zbQ4 * 1 + zbQ5 * 1 + zbQ6 * 0 + zbQ7 * 0 + zbQ8 * 1 + zbQ9 * 1 + zbQ10 * 1 + zbQ11 * 1 + zbQ12 * 1 + zbQ13 * 0 + zbQ14 * 1 + zbQ15 * 1 + zbQ16 * 0 = 4 ∧
      zbQ0 * 0 + zbQ1 * 0 + zbQ2 * 0 + zbQ3 * 0 + zbQ4 * 1 + zbQ5 * 1 + zbQ6 * 1 + zbQ7 * 1 + zbQ8 * 1 + zbQ9 * 0 + zbQ10 * 0 + zbQ11 * 1 + zbQ12 * 0 + zbQ13 * 0 + zbQ14 * 0 + zbQ15 * 1 + zbQ16 * 1 = 3 ∧
      zbQ0 * 1 + zbQ1 * 1 + zbQ2 * 1 + zbQ3 * 1 + zbQ4 * 1 + zbQ5 * 1 + zbQ6 * 1 + zbQ7 * 1 + zbQ8 * 1 + zbQ9 * 0 + zbQ10 * 0 + zbQ11 * 0 + zbQ12 * 1 + zbQ13 * 1 + zbQ14 * 1 + zbQ15 * 1 + zbQ16 * 1 = 5)
    : (1 ≤ zbQ11) ∨ (1 ≤ zbQ10) ∨ (1 ≤ zbQ9) := by
  obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,total,e9,e10,e3,e5,e2,e6⟩ := _b
  clear e9 e10 e3 e5 e2
  omega
end A21L45.Energy.C20
