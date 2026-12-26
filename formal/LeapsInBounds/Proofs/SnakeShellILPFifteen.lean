module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.HypercubeShell
import LeapsInBounds.Proofs.HypercubeF1Cuts
import LeapsInBounds.Proofs.HypercubeStarCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Snakes in the 15-cube: the complement-shell LP with integer rounding

`s(15) ≤ 15964`. The lemmas are the ones used by `ShellLPBounds.snake_13_upper`:
the shell identities `shell_sum`, `shell_deg1` and `eightF5_identity`, the cut
`snake_c3_sharp`, the star cut `zemor_c5_star_snake`, and the empty-square cut
`f5_univ_p0_lower` with `t = 13`. The exact LP
optimum is `|S| ≤ 6237152317/390651 ≈ 15966.05`, which gives
`s(15) ≤ 15965`; integrality closes the gap to `15964`. The arithmetic core
`arith` shows that no integer point of this system has `|S| ≥ 15966`: a
branch-and-bound over 7 cases, each infeasible for the LP and closed by
`linarith`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.SnakeShellILPFifteen

open LeapsInBounds.SnakeInTheBox LeapsInBounds.Proofs.HypercubeShell

/-- The arithmetic core: the shell identities and the three cuts, with all
variables integers, force `s ≤ 15965`. A branch-and-bound
over 7 cases; `linarith` closes each case with an LP certificate. -/
private theorem arith (s y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 F : Int)
    (hE1 : s + y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 + y11 + y12 + y13
        + y14 = 32768)
    (hE2 : -13 * s + y1 + 2 * y2 + 3 * y3 + 4 * y4 + 5 * y5 + 6 * y6 + 7 * y7 + 8 * y8 + 9 * y9
        + 10 * y10 + 11 * y11 + 12 * y12 + 13 * y13 + 14 * y14 = 2)
    (hEF : 732 * s - 4 * y2 - 12 * y3 - 24 * y4 - 40 * y5 - 60 * y6 - 84 * y7 - 112 * y8
        - 144 * y9 - 180 * y10 - 220 * y11 - 264 * y12 - 312 * y13 - 364 * y14 + F = 6881176)
    (hF5U13 : 15 * y0 - y14 - F ≤ 0)
    (hC3 : -2 * s - y12 + 4 * y13 + 16 * y14 ≤ 168)
    (hSTAR : s - 8 * y1 - 16 * y2 - 24 * y3 - 32 * y4 - 40 * y5 - 48 * y6 - 56 * y7 - 64 * y8
        - 72 * y9 - 80 * y10 ≤ 7)
    (h0y1 : 0 ≤ y1) (h0y2 : 0 ≤ y2) (h0y3 : 0 ≤ y3) (h0y4 : 0 ≤ y4) (h0y5 : 0 ≤ y5)
        (h0y6 : 0 ≤ y6) (h0y7 : 0 ≤ y7) (h0y8 : 0 ≤ y8) (h0y9 : 0 ≤ y9) (h0y11 : 0 ≤ y11)
        (h0y14 : 0 ≤ y14) :
    s ≤ 15965 := by
  by_contra hcon
  have hs : 15966 ≤ s := by omega
  obtain hb0 | hb0 : y10 ≤ 199 ∨ 200 ≤ y10 := by omega
  · obtain hb1 | hb1 : y9 ≤ 0 ∨ 1 ≤ y9 := by omega
    · obtain hb2 | hb2 : y8 ≤ 0 ∨ 1 ≤ y8 := by omega
      · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb0, hb1, hb2, h0y2, h0y3, h0y4,
          h0y5, h0y6, h0y7, h0y11, h0y14]
      · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb2, h0y1, h0y2, h0y3, h0y4, h0y5,
          h0y6, h0y7, h0y9, h0y11, h0y14]
    · obtain hb2 | hb2 : F ≤ 4185 ∨ 4186 ≤ F := by omega
      · obtain hb3 | hb3 : y10 ≤ 198 ∨ 199 ≤ y10 := by omega
        · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb2, hb3, h0y2, h0y3, h0y4, h0y5,
            h0y6, h0y7, h0y8, h0y11, h0y14]
        · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb1, hb2, hb3, h0y2, h0y3, h0y4, h0y5,
            h0y6, h0y7, h0y8, h0y11, h0y14]
      · obtain hb3 | hb3 : y10 ≤ 198 ∨ 199 ≤ y10 := by omega
        · linarith only [hs, hE2, hEF, hC3, hSTAR, hb2, hb3, h0y1, h0y2, h0y3, h0y4, h0y5, h0y6,
            h0y7, h0y8, h0y11, h0y14]
        · linarith only [hs, hE2, hEF, hC3, hb1, hb2, hb3, h0y1, h0y2, h0y3, h0y4, h0y5, h0y6,
            h0y7, h0y8, h0y11, h0y14]
  · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb0, h0y1, h0y2, h0y3, h0y4, h0y5, h0y6, h0y7,
      h0y8, h0y9, h0y11, h0y14]

/-- Every snake in `Q_15` has length at most `15964`. -/
theorem upper : UpperBound 15 15964 := by
  intro L p hp
  by_cases hbig : 52 < L + 1
  swap; · omega
  have hL : 1 ≤ L := by omega
  let G := CubeSubgraph.ofSnake hp hL
  have hcard : G.S.card = L + 1 := CubeSubgraph.ofSnake_card hp hL
  have hsn : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp hL
  have hyn : G.ym 15 = 0 := G.yn_eq_zero (by omega) (by simp [hsn, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (15 + 1), (G.ym k : Int)) =
      (2 ^ 15 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (15 + 1), (k : Int) * (G.ym k : Int)) -
      (13 : Int) * (G.S.card : Int) = 2 := by
    have h2 : ∑ k ∈ Finset.range (15 + 1), k * G.ym k = 13 * G.S.card + 2 := by
      simpa [hsn] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (15 + 1), (k : Int) * (G.ym k : Int)) =
        (13 : Int) * (G.S.card : Int) + 2 := by exact_mod_cast h2
    omega
  have hF5id := G.eightF5_identity (by omega) (by omega)
  have hC3 := G.snake_c3_sharp (by omega) hsn (by omega)
  have hstar_nat := zemor_c5_star_snake hp (by omega) hL
  have hstar : ((G.S.card : Nat) : Int) ≤
      8 * ∑ k ∈ Finset.range (mStar 15 + 1), (k : Int) * (G.ym k : Int) + 7 := by
    rw [hcard]; exact_mod_cast hstar_nat
  have hF5 := G.f5_univ_p0_lower 13 (by omega) hyn
  have hF0 : (0 : Int) ≤ (G.eightF5 : Int) := Int.natCast_nonneg _
  simp only [hsn, ↓reduceIte, cTop, mStar, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero,
    mul_zero] at hE1 hE2 hF5id hC3 hstar hF5
  push_cast at hE1 hE2 hF5id hC3 hstar hF5
  norm_num at hE1 hE2 hF5id hC3 hstar hF5
  have key := arith
    ((L : Int) + 1) (G.ym 0 : Int) (G.ym 1 : Int) (G.ym 2 : Int) (G.ym 3 : Int) (G.ym 4 : Int)
    (G.ym 5 : Int) (G.ym 6 : Int) (G.ym 7 : Int) (G.ym 8 : Int) (G.ym 9 : Int) (G.ym 10 : Int)
    (G.ym 11 : Int) (G.ym 12 : Int) (G.ym 13 : Int) (G.ym 14 : Int) (G.eightF5 : Int)
    (by linarith only [hE1]) (by linarith only [hE2]) (by linarith only [hF5id])
    (by linarith only [hF5]) (by linarith only [hC3]) (by linarith only [hstar])
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega)
  omega

end LeapsInBounds.Proofs.SnakeShellILPFifteen
