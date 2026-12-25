module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.HypercubeShell
import LeapsInBounds.Proofs.HypercubeF1Cuts
import LeapsInBounds.Proofs.HypercubeStarCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Coils in the 14-cube: integer rounding of the shell LP

`c(14) ≤ 7966`. The exact optimum of the complement-shell LP over the cuts
in this library is `|S| ≤ 5549064192/696415 ≈ 7968.04`, so `c(14) ≤ 7968`;
integrality closes the gap to `7966`. The lemmas are the ones used by
`ShellLPBounds.coil_13_upper` and `CoilShellLPFourteen`: the shell identities
`shell_sum`, `shell_deg1` and `eightF5_identity`, the cut `c3_coil_sharp`, the
star cut `zemor_c5_star_coil`, and the empty-square cut `f5_univ_p0_lower` with
`t = 12`, plus `m` even (`coil_even_length`). The arithmetic core `arith`
shows that no integer point of this system has `|S| ≥ 7968`: a branch-and-bound
over 7 cases, each infeasible for the LP and closed by `linarith`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CoilShellILPFourteen

open LeapsInBounds.SnakeInTheBox LeapsInBounds.Proofs.HypercubeShell

/-- The arithmetic core: the shell identities and the three cuts, with all
variables integers and `s` even, force `s ≤ 7966`. A branch-and-bound
over 7 cases; `linarith` closes each case with an LP certificate. -/
private theorem arith (s y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 F : Int)
    (hE1 : s + y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 + y11 + y12 + y13 = 16384)
    (hE2 : -12 * s + y1 + 2 * y2 + 3 * y3 + 4 * y4 + 5 * y5 + 6 * y6 + 7 * y7 + 8 * y8 + 9 * y9
        + 10 * y10 + 11 * y11 + 12 * y12 + 13 * y13 = 0)
    (hEF : 628 * s - 4 * y2 - 12 * y3 - 24 * y4 - 40 * y5 - 60 * y6 - 84 * y7 - 112 * y8
        - 144 * y9 - 180 * y10 - 220 * y11 - 264 * y12 - 312 * y13 + F = 2981888)
    (hF5U12 : 14 * y0 - y13 - F ≤ 0)
    (hC3 : -2 * s - y11 + 4 * y12 + 14 * y13 ≤ 0)
    (hSTAR : s - 8 * y1 - 16 * y2 - 24 * y3 - 32 * y4 - 40 * y5 - 48 * y6 - 56 * y7 - 64 * y8
        - 72 * y9 ≤ 0)
    (h0y1 : 0 ≤ y1) (h0y2 : 0 ≤ y2) (h0y3 : 0 ≤ y3) (h0y4 : 0 ≤ y4) (h0y5 : 0 ≤ y5)
        (h0y6 : 0 ≤ y6) (h0y7 : 0 ≤ y7) (h0y8 : 0 ≤ y8) (h0y10 : 0 ≤ y10) (h0y13 : 0 ≤ y13)
    (hpar : s % 2 = 0) :
    s ≤ 7966 := by
  by_contra hcon
  have hs : 7968 ≤ s := by omega
  obtain hb0 | hb0 : F ≤ 1982 ∨ 1983 ≤ F := by omega
  · obtain hb1 | hb1 : y0 ≤ 141 ∨ 142 ≤ y0 := by omega
    · obtain hb2 | hb2 : y9 ≤ 110 ∨ 111 ≤ y9 := by omega
      · obtain hb3 | hb3 : y8 ≤ 0 ∨ 1 ≤ y8 := by omega
        · linarith only [hs, hE1, hE2, hEF, hF5U12, hC3, hSTAR, hb2, hb3, h0y2, h0y3, h0y4, h0y5,
            h0y6, h0y10, h0y13]
        · linarith only [hs, hE1, hE2, hEF, hF5U12, hC3, hSTAR, hb1, hb3, h0y2, h0y3, h0y4, h0y5,
            h0y6, h0y7, h0y10, h0y13]
      · linarith only [hs, hE1, hE2, hEF, hF5U12, hC3, hb1, hb2, h0y2, h0y3, h0y4, h0y5, h0y6,
          h0y7, h0y8, h0y10, h0y13]
    · linarith only [hs, hE1, hE2, hEF, hF5U12, hSTAR, hb0, hb1, h0y1, h0y2, h0y3, h0y4, h0y5,
        h0y6, h0y7, h0y8, h0y10]
  · obtain hb1 | hb1 : y0 ≤ 141 ∨ 142 ≤ y0 := by omega
    · obtain hb2 | hb2 : y9 ≤ 110 ∨ 111 ≤ y9 := by omega
      · linarith only [hs, hE1, hE2, hEF, hC3, hSTAR, hb0, hb1, hb2, h0y2, h0y3, h0y4, h0y5, h0y6,
          h0y7, h0y10, h0y13]
      · linarith only [hs, hE1, hE2, hEF, hC3, hb0, hb1, hb2, h0y2, h0y3, h0y4, h0y5, h0y6, h0y7,
          h0y8, h0y10, h0y13]
    · linarith only [hs, hE1, hE2, hC3, hSTAR, hb1, h0y1, h0y2, h0y3, h0y4, h0y5, h0y6, h0y7, h0y8,
        h0y10, h0y13]

/-- Every coil in `Q_14` has length at most `7966`. -/
theorem upper : CoilUpperBound 14 7966 := by
  intro m c hc
  by_cases hbig : 48 < m
  swap; · omega
  have heven : m % 2 = 0 := coil_even_length hc
  let G := CubeSubgraph.ofCoil hc
  have hcard : G.S.card = m := CubeSubgraph.ofCoil_card hc
  have hsn : G.isSnake = false := CubeSubgraph.ofCoil_isSnake hc
  have hyn : G.ym 14 = 0 := G.yn_eq_zero (by omega) (by simp [hsn, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (14 + 1), (G.ym k : Int)) =
      (2 ^ 14 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (14 + 1), (k : Int) * (G.ym k : Int)) -
      (12 : Int) * (G.S.card : Int) = 0 := by
    have h2 : ∑ k ∈ Finset.range (14 + 1), k * G.ym k = 12 * G.S.card + 0 := by
      simpa [hsn] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (14 + 1), (k : Int) * (G.ym k : Int)) =
        (12 : Int) * (G.S.card : Int) + 0 := by exact_mod_cast h2
    omega
  have hF5id := G.eightF5_identity (by omega) (by omega)
  have hC3 := G.c3_coil_sharp (by omega) hsn (by omega)
  have hstar_nat := zemor_c5_star_coil hc (by omega) (by omega)
  have hstar : ((G.S.card : Nat) : Int) ≤
      8 * ∑ k ∈ Finset.range (mStar 14 + 1), (k : Int) * (G.ym k : Int) := by
    rw [hcard]; exact_mod_cast hstar_nat
  have hF5 := G.f5_univ_p0_lower 12 (by omega) hyn
  have hF0 : (0 : Int) ≤ (G.eightF5 : Int) := Int.natCast_nonneg _
  simp only [hsn, Bool.false_eq_true, ↓reduceIte, cTop, mStar, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero,
    mul_zero] at hE1 hE2 hF5id hC3 hstar hF5
  push_cast at hE1 hE2 hF5id hC3 hstar hF5
  norm_num at hE1 hE2 hF5id hC3 hstar hF5
  have key := arith
    (m : Int) (G.ym 0 : Int) (G.ym 1 : Int) (G.ym 2 : Int) (G.ym 3 : Int) (G.ym 4 : Int)
    (G.ym 5 : Int) (G.ym 6 : Int) (G.ym 7 : Int) (G.ym 8 : Int) (G.ym 9 : Int) (G.ym 10 : Int)
    (G.ym 11 : Int) (G.ym 12 : Int) (G.ym 13 : Int) (G.eightF5 : Int)
    (by linarith only [hE1]) (by linarith only [hE2]) (by linarith only [hF5id])
    (by linarith only [hF5]) (by linarith only [hC3]) (by linarith only [hstar])
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega)
  omega

end LeapsInBounds.Proofs.CoilShellILPFourteen
