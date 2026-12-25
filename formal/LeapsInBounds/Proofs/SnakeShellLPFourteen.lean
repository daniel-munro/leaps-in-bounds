module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.HypercubeShell
import LeapsInBounds.Proofs.HypercubeF1Cuts
import LeapsInBounds.Proofs.HypercubeStarCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Snakes in the 14-cube: the complement-shell LP

`s(14) ≤ 7968`. The lemmas are the ones used by `ShellLPBounds.snake_13_upper`:
the shell identities `shell_sum`, `shell_deg1` and `eightF5_identity`, the cut
`snake_c3_sharp`, the star cut `zemor_c5_star_snake`, and the empty-square cut
`f5_univ_p0_lower` with `t = 12`. The exact LP
optimum is `|S| ≤ 5550369337/696415 ≈ 7969.92`, so a snake has at most `7969`
vertices and length at most `7968`; `arith` checks this with `linarith`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.SnakeShellLPFourteen

open LeapsInBounds.SnakeInTheBox LeapsInBounds.Proofs.HypercubeShell

/-- The arithmetic core: the shell identities and the three cuts, with all
variables integers, force `s ≤ 7969`. One LP certificate,
found by `linarith`. -/
private theorem arith (s y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 F : Int)
    (hE1 : s + y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 + y11 + y12 + y13 = 16384)
    (hE2 : -12 * s + y1 + 2 * y2 + 3 * y3 + 4 * y4 + 5 * y5 + 6 * y6 + 7 * y7 + 8 * y8 + 9 * y9
        + 10 * y10 + 11 * y11 + 12 * y12 + 13 * y13 = 2)
    (hEF : 628 * s - 4 * y2 - 12 * y3 - 24 * y4 - 40 * y5 - 60 * y6 - 84 * y7 - 112 * y8
        - 144 * y9 - 180 * y10 - 220 * y11 - 264 * y12 - 312 * y13 + F = 2981792)
    (hF5U12 : 14 * y0 - y13 - F ≤ 0)
    (hC3 : -2 * s - y11 + 4 * y12 + 14 * y13 ≤ 156)
    (hSTAR : s - 8 * y1 - 16 * y2 - 24 * y3 - 32 * y4 - 40 * y5 - 48 * y6 - 56 * y7 - 64 * y8
        - 72 * y9 ≤ 7)
    (h0y1 : 0 ≤ y1) (h0y2 : 0 ≤ y2) (h0y3 : 0 ≤ y3) (h0y4 : 0 ≤ y4) (h0y5 : 0 ≤ y5)
        (h0y6 : 0 ≤ y6) (h0y7 : 0 ≤ y7) (h0y8 : 0 ≤ y8) (h0y10 : 0 ≤ y10) (h0y13 : 0 ≤ y13) :
    s ≤ 7969 := by
  by_contra hcon
  have hs : 7970 ≤ s := by omega
  linarith only [hs, hE1, hE2, hEF, hF5U12, hC3, hSTAR, h0y1, h0y2, h0y3, h0y4, h0y5, h0y6, h0y7,
      h0y8, h0y10, h0y13]

/-- Every snake in `Q_14` has length at most `7968`. -/
theorem upper : UpperBound 14 7968 := by
  intro L p hp
  by_cases hbig : 48 < L + 1
  swap; · omega
  have hL : 1 ≤ L := by omega
  let G := CubeSubgraph.ofSnake hp hL
  have hcard : G.S.card = L + 1 := CubeSubgraph.ofSnake_card hp hL
  have hsn : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp hL
  have hyn : G.ym 14 = 0 := G.yn_eq_zero (by omega) (by simp [hsn, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (14 + 1), (G.ym k : Int)) =
      (2 ^ 14 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (14 + 1), (k : Int) * (G.ym k : Int)) -
      (12 : Int) * (G.S.card : Int) = 2 := by
    have h2 : ∑ k ∈ Finset.range (14 + 1), k * G.ym k = 12 * G.S.card + 2 := by
      simpa [hsn] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (14 + 1), (k : Int) * (G.ym k : Int)) =
        (12 : Int) * (G.S.card : Int) + 2 := by exact_mod_cast h2
    omega
  have hF5id := G.eightF5_identity (by omega) (by omega)
  have hC3 := G.snake_c3_sharp (by omega) hsn (by omega)
  have hstar_nat := zemor_c5_star_snake hp (by omega) hL
  have hstar : ((G.S.card : Nat) : Int) ≤
      8 * ∑ k ∈ Finset.range (mStar 14 + 1), (k : Int) * (G.ym k : Int) + 7 := by
    rw [hcard]; exact_mod_cast hstar_nat
  have hF5 := G.f5_univ_p0_lower 12 (by omega) hyn
  have hF0 : (0 : Int) ≤ (G.eightF5 : Int) := Int.natCast_nonneg _
  simp only [hsn, ↓reduceIte, cTop, mStar, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero,
    mul_zero] at hE1 hE2 hF5id hC3 hstar hF5
  push_cast at hE1 hE2 hF5id hC3 hstar hF5
  norm_num at hE1 hE2 hF5id hC3 hstar hF5
  have key := arith
    ((L : Int) + 1) (G.ym 0 : Int) (G.ym 1 : Int) (G.ym 2 : Int) (G.ym 3 : Int) (G.ym 4 : Int)
    (G.ym 5 : Int) (G.ym 6 : Int) (G.ym 7 : Int) (G.ym 8 : Int) (G.ym 9 : Int) (G.ym 10 : Int)
    (G.ym 11 : Int) (G.ym 12 : Int) (G.ym 13 : Int) (G.eightF5 : Int)
    (by linarith only [hE1]) (by linarith only [hE2]) (by linarith only [hF5id])
    (by linarith only [hF5]) (by linarith only [hC3]) (by linarith only [hstar])
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega)
  omega

end LeapsInBounds.Proofs.SnakeShellLPFourteen
