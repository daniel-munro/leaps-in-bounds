module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.HypercubeShell
import LeapsInBounds.Proofs.HypercubeF1Cuts
import LeapsInBounds.Proofs.HypercubeStarCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Coils in the 15-cube: integer rounding of the shell LP

`c(15) ≤ 15962`. The exact optimum of the complement-shell LP over the cuts
in this library is `|S| ≤ 2078801920/130217 ≈ 15964.14`, so `c(15) ≤ 15964`;
integrality closes the gap to `15962`. The lemmas are the ones used by
`ShellLPBounds.coil_13_upper` and `CoilShellLPFifteen`: the shell identities
`shell_sum`, `shell_deg1` and `eightF5_identity`, the cut `c3_coil_sharp`, the
star cut `zemor_c5_star_coil`, and the empty-square cut `f5_univ_p0_lower` with
`t = 13`, plus `m` even (`coil_even_length`). The arithmetic core `arith`
shows that no integer point of this system has `|S| ≥ 15964`: a branch-and-bound
over 75 cases, each infeasible for the LP and closed by `linarith`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CoilShellILPFifteen

open LeapsInBounds.SnakeInTheBox LeapsInBounds.Proofs.HypercubeShell

/-- The arithmetic core: the shell identities and the three cuts, with all
variables integers and `s` even, force `s ≤ 15962`. A branch-and-bound
over 75 cases; `linarith` closes each case with an LP certificate. -/
private theorem arith (s y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 F : Int)
    (hE1 : s + y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 + y11 + y12 + y13
        + y14 = 32768)
    (hE2 : -13 * s + y1 + 2 * y2 + 3 * y3 + 4 * y4 + 5 * y5 + 6 * y6 + 7 * y7 + 8 * y8 + 9 * y9
        + 10 * y10 + 11 * y11 + 12 * y12 + 13 * y13 + 14 * y14 = 0)
    (hEF : 732 * s - 4 * y2 - 12 * y3 - 24 * y4 - 40 * y5 - 60 * y6 - 84 * y7 - 112 * y8
        - 144 * y9 - 180 * y10 - 220 * y11 - 264 * y12 - 312 * y13 - 364 * y14 + F = 6881280)
    (hF5U13 : 15 * y0 - y14 - F ≤ 0)
    (hC3 : -2 * s - y12 + 4 * y13 + 16 * y14 ≤ 0)
    (hSTAR : s - 8 * y1 - 16 * y2 - 24 * y3 - 32 * y4 - 40 * y5 - 48 * y6 - 56 * y7 - 64 * y8
        - 72 * y9 - 80 * y10 ≤ 0)
    (h0y1 : 0 ≤ y1) (h0y2 : 0 ≤ y2) (h0y3 : 0 ≤ y3) (h0y4 : 0 ≤ y4) (h0y5 : 0 ≤ y5)
        (h0y6 : 0 ≤ y6) (h0y7 : 0 ≤ y7) (h0y8 : 0 ≤ y8) (h0y9 : 0 ≤ y9) (h0y11 : 0 ≤ y11)
        (h0y14 : 0 ≤ y14)
    (hpar : s % 2 = 0) :
    s ≤ 15962 := by
  by_contra hcon
  have hs : 15964 ≤ s := by omega
  obtain hb0 | hb0 : y12 ≤ 6673 ∨ 6674 ≤ y12 := by omega
  · obtain hb1 | hb1 : y10 ≤ 199 ∨ 200 ≤ y10 := by omega
    · obtain hb2 | hb2 : y9 ≤ 0 ∨ 1 ≤ y9 := by omega
      · obtain hb3 | hb3 : y11 ≤ 0 ∨ 1 ≤ y11 := by omega
        · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb0, hb1, hb2, hb3, h0y1, h0y2, h0y3,
            h0y4, h0y5, h0y6, h0y7, h0y14]
        · obtain hb4 | hb4 : y0 ≤ 280 ∨ 281 ≤ y0 := by omega
          · obtain hb5 | hb5 : y1 ≤ 0 ∨ 1 ≤ y1 := by omega
            · obtain hb6 | hb6 : y2 ≤ 0 ∨ 1 ≤ y2 := by omega
              · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb1, hb2, hb3, hb4, hb5, hb6,
                  h0y4, h0y5, h0y6, h0y7, h0y14]
              · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb1, hb2, hb3, hb6, h0y1,
                  h0y3, h0y4, h0y5, h0y6, h0y7, h0y14]
            · obtain hb6 | hb6 : y0 ≤ 279 ∨ 280 ≤ y0 := by omega
              · obtain hb7 | hb7 : y8 ≤ 0 ∨ 1 ≤ y8 := by omega
                · obtain hb8 | hb8 : y1 ≤ 5 ∨ 6 ≤ y1 := by omega
                  · obtain hb9 | hb9 : F ≤ 4139 ∨ 4140 ≤ F := by omega
                    · obtain hb10 | hb10 : y12 ≤ 6672 ∨ 6673 ≤ y12 := by omega
                      · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb1, hb2, hb7, hb8,
                          hb9, hb10, h0y3, h0y4, h0y5, h0y6, h0y14]
                      · obtain hb11 | hb11 : y13 ≤ 9649 ∨ 9650 ≤ y13 := by omega
                        · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb0, hb1, hb2, hb7,
                            hb8, hb9, hb11, h0y3, h0y4, h0y5, h0y6]
                        · linarith only [hs, hE1, hE2, hEF, hF5U13, hSTAR, hb1, hb2, hb3, hb7, hb8,
                            hb9, hb10, hb11, h0y3, h0y4, h0y5, h0y6, h0y14]
                    · obtain hb10 | hb10 : y12 ≤ 6672 ∨ 6673 ≤ y12 := by omega
                      · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb1, hb2, hb7, hb9,
                          hb10, h0y2, h0y3, h0y4, h0y5, h0y6, h0y14]
                      · obtain hb11 | hb11 : y13 ≤ 9649 ∨ 9650 ≤ y13 := by omega
                        · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb0, hb1, hb2, hb7,
                            hb9, hb11, h0y2, h0y3, h0y4, h0y5, h0y6]
                        · linarith only [hs, hE1, hE2, hEF, hF5U13, hSTAR, hb1, hb2, hb3, hb7, hb8,
                            hb10, hb11, h0y2, h0y3, h0y4, h0y5, h0y6, h0y14]
                  · obtain hb9 | hb9 : F ≤ 4126 ∨ 4127 ≤ F := by omega
                    · obtain hb10 | hb10 : y12 ≤ 6672 ∨ 6673 ≤ y12 := by omega
                      · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb9, hb10, h0y2,
                          h0y3, h0y4, h0y5, h0y6, h0y7, h0y8, h0y9, h0y14]
                      · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb3, hb9, hb10, h0y2,
                          h0y3, h0y4, h0y5, h0y6, h0y7, h0y8, h0y9]
                    · obtain hb10 | hb10 : y12 ≤ 6672 ∨ 6673 ≤ y12 := by omega
                      · linarith only [hs, hE2, hEF, hC3, hSTAR, hb8, hb9, hb10, h0y2, h0y3, h0y4,
                          h0y5, h0y6, h0y7, h0y8, h0y9, h0y14]
                      · linarith only [hs, hE2, hEF, hC3, hSTAR, hb3, hb8, hb9, hb10, h0y2, h0y3,
                          h0y4, h0y5, h0y6, h0y7, h0y8, h0y9]
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb3, hb6, hb7, h0y2, h0y3,
                    h0y4, h0y5, h0y6, h0y7, h0y9, h0y14]
              · linarith only [hs, hE1, hE2, hC3, hSTAR, hb1, hb2, hb3, hb5, hb6, h0y2, h0y3, h0y4,
                  h0y5, h0y6, h0y7, h0y14]
          · linarith only [hs, hE1, hE2, hC3, hSTAR, hb1, hb2, hb3, hb4, h0y1, h0y2, h0y3, h0y4,
              h0y5, h0y6, h0y7, h0y14]
      · obtain hb3 | hb3 : y10 ≤ 198 ∨ 199 ≤ y10 := by omega
        · obtain hb4 | hb4 : y11 ≤ 0 ∨ 1 ≤ y11 := by omega
          · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb0, hb3, hb4, h0y1, h0y2, h0y3, h0y4,
              h0y5, h0y6, h0y7, h0y8, h0y14]
          · obtain hb5 | hb5 : y0 ≤ 280 ∨ 281 ≤ y0 := by omega
            · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb3, hb4, hb5, h0y2, h0y3,
                h0y4, h0y5, h0y6, h0y7, h0y8, h0y14]
            · linarith only [hs, hE1, hE2, hC3, hSTAR, hb3, hb4, hb5, h0y1, h0y2, h0y3, h0y4, h0y5,
                h0y6, h0y7, h0y8, h0y14]
        · obtain hb4 | hb4 : y11 ≤ 0 ∨ 1 ≤ y11 := by omega
          · obtain hb5 | hb5 : y9 ≤ 1 ∨ 2 ≤ y9 := by omega
            · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb0, hb1, hb4, hb5, h0y1, h0y2, h0y3,
                h0y4, h0y5, h0y6, h0y7, h0y14]
            · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb3, hb5, h0y1, h0y2, h0y3, h0y4,
                h0y5, h0y6, h0y7, h0y8, h0y11, h0y14]
          · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb2, hb3, hb4, h0y1, h0y2, h0y3, h0y4,
              h0y5, h0y6, h0y7, h0y8, h0y14]
    · obtain hb2 | hb2 : y0 ≤ 280 ∨ 281 ≤ y0 := by omega
      · obtain hb3 | hb3 : y1 ≤ 0 ∨ 1 ≤ y1 := by omega
        · obtain hb4 | hb4 : y2 ≤ 0 ∨ 1 ≤ y2 := by omega
          · obtain hb5 | hb5 : y3 ≤ 0 ∨ 1 ≤ y3 := by omega
            · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb1, hb2, hb3, hb4, hb5, h0y5, h0y6,
                h0y7, h0y8, h0y9, h0y11, h0y14]
            · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb1, hb5, h0y1, h0y2, h0y4, h0y5,
                h0y6, h0y7, h0y8, h0y9, h0y11, h0y14]
          · obtain hb5 | hb5 : y0 ≤ 279 ∨ 280 ≤ y0 := by omega
            · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb1, hb3, hb5, h0y3, h0y4, h0y5, h0y6,
                h0y7, h0y8, h0y9, h0y11, h0y14]
            · linarith only [hs, hE1, hE2, hC3, hb1, hb4, hb5, h0y1, h0y3, h0y4, h0y5, h0y6, h0y7,
                h0y8, h0y9, h0y11, h0y14]
        · obtain hb4 | hb4 : y0 ≤ 279 ∨ 280 ≤ y0 := by omega
          · obtain hb5 | hb5 : y1 ≤ 1 ∨ 2 ≤ y1 := by omega
            · obtain hb6 | hb6 : y2 ≤ 0 ∨ 1 ≤ y2 := by omega
              · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb1, hb4, hb5, hb6, h0y4, h0y5,
                  h0y6, h0y7, h0y8, h0y9, h0y11, h0y14]
              · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb1, hb3, hb6, h0y3, h0y4, h0y5,
                  h0y6, h0y7, h0y8, h0y9, h0y11, h0y14]
            · obtain hb6 | hb6 : y0 ≤ 278 ∨ 279 ≤ y0 := by omega
              · obtain hb7 | hb7 : y1 ≤ 2 ∨ 3 ≤ y1 := by omega
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb1, hb6, hb7, h0y3, h0y4, h0y5,
                    h0y6, h0y7, h0y8, h0y9, h0y11, h0y14]
                · obtain hb8 | hb8 : y0 ≤ 277 ∨ 278 ≤ y0 := by omega
                  · obtain hb9 | hb9 : y13 ≤ 9650 ∨ 9651 ≤ y13 := by omega
                    · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb0, hb1, hb8, hb9, h0y2,
                        h0y3, h0y4, h0y5, h0y6, h0y7, h0y8, h0y9]
                    · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb0, hb2, hb9, h0y2,
                        h0y3, h0y4, h0y5, h0y6, h0y7, h0y8, h0y9, h0y14]
                  · linarith only [hs, hE1, hE2, hC3, hb1, hb7, hb8, h0y2, h0y3, h0y4, h0y5, h0y6,
                      h0y7, h0y8, h0y9, h0y11, h0y14]
              · linarith only [hs, hE1, hE2, hC3, hb1, hb5, hb6, h0y2, h0y3, h0y4, h0y5, h0y6,
                  h0y7, h0y8, h0y9, h0y11, h0y14]
          · linarith only [hs, hE1, hE2, hC3, hb0, hb1, hb3, hb4, h0y2, h0y3, h0y4, h0y5, h0y6,
              h0y7, h0y8, h0y9, h0y14]
      · linarith only [hs, hE1, hE2, hC3, hb0, hb1, hb2, h0y1, h0y2, h0y3, h0y4, h0y5, h0y6, h0y7,
          h0y8, h0y9, h0y14]
  · obtain hb1 | hb1 : y10 ≤ 199 ∨ 200 ≤ y10 := by omega
    · obtain hb2 | hb2 : y9 ≤ 0 ∨ 1 ≤ y9 := by omega
      · obtain hb3 | hb3 : y8 ≤ 0 ∨ 1 ≤ y8 := by omega
        · obtain hb4 | hb4 : y0 ≤ 275 ∨ 276 ≤ y0 := by omega
          · obtain hb5 | hb5 : y13 ≤ 9649 ∨ 9650 ≤ y13 := by omega
            · obtain hb6 | hb6 : y12 ≤ 6674 ∨ 6675 ≤ y12 := by omega
              · obtain hb7 | hb7 : y11 ≤ 0 ∨ 1 ≤ y11 := by omega
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb1, hb2, hb3, hb5, hb6, hb7,
                    h0y2, h0y3, h0y4, h0y5, h0y6, h0y7]
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb0, hb4, hb7, h0y2, h0y3,
                    h0y4, h0y5, h0y6, h0y7, h0y8, h0y9]
              · obtain hb7 | hb7 : y14 ≤ 0 ∨ 1 ≤ y14 := by omega
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hSTAR, hb4, hb6, hb7, h0y2, h0y3, h0y4,
                    h0y5, h0y6, h0y7, h0y8, h0y9, h0y11]
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb4, hb7, h0y2, h0y3, h0y4,
                    h0y5, h0y6, h0y7, h0y8, h0y9, h0y11]
            · linarith only [hs, hE1, hE2, hEF, hF5U13, hSTAR, hb0, hb1, hb2, hb3, hb5, h0y2, h0y3,
                h0y4, h0y5, h0y6, h0y7, h0y11, h0y14]
          · obtain hb5 | hb5 : y13 ≤ 9649 ∨ 9650 ≤ y13 := by omega
            · obtain hb6 | hb6 : y12 ≤ 6674 ∨ 6675 ≤ y12 := by omega
              · obtain hb7 | hb7 : y11 ≤ 0 ∨ 1 ≤ y11 := by omega
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
                    h0y2, h0y3, h0y4, h0y5, h0y6]
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb0, hb1, hb2, hb3, hb4,
                    hb7, h0y2, h0y3, h0y4, h0y5, h0y6]
              · obtain hb7 | hb7 : y14 ≤ 0 ∨ 1 ≤ y14 := by omega
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hSTAR, hb1, hb2, hb3, hb4, hb6, hb7,
                    h0y2, h0y3, h0y4, h0y5, h0y6, h0y11]
                · obtain hb8 | hb8 : y7 ≤ 0 ∨ 1 ≤ y7 := by omega
                  · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb1, hb2, hb3, hb4, hb7,
                      hb8, h0y2, h0y3, h0y4, h0y5, h0y11]
                  · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb7, hb8, h0y1, h0y2,
                      h0y3, h0y4, h0y5, h0y6, h0y8, h0y9, h0y11]
            · linarith only [hs, hE1, hE2, hEF, hF5U13, hSTAR, hb0, hb1, hb2, hb3, hb4, hb5, h0y2,
                h0y3, h0y4, h0y5, h0y6, h0y11, h0y14]
        · obtain hb4 | hb4 : y13 ≤ 9649 ∨ 9650 ≤ y13 := by omega
          · obtain hb5 | hb5 : y12 ≤ 6674 ∨ 6675 ≤ y12 := by omega
            · obtain hb6 | hb6 : y11 ≤ 0 ∨ 1 ≤ y11 := by omega
              · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb1, hb2, hb4, hb5, hb6, h0y1, h0y2,
                  h0y3, h0y4, h0y5, h0y6, h0y7]
              · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb0, hb3, hb6, h0y1, h0y2,
                  h0y3, h0y4, h0y5, h0y6, h0y7, h0y9]
            · obtain hb6 | hb6 : y14 ≤ 0 ∨ 1 ≤ y14 := by omega
              · linarith only [hs, hE1, hE2, hEF, hF5U13, hSTAR, hb3, hb5, hb6, h0y1, h0y2, h0y3,
                  h0y4, h0y5, h0y6, h0y7, h0y9, h0y11]
              · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb3, hb6, h0y1, h0y2, h0y3,
                  h0y4, h0y5, h0y6, h0y7, h0y9, h0y11]
          · linarith only [hs, hE1, hE2, hEF, hF5U13, hSTAR, hb0, hb1, hb2, hb4, h0y1, h0y2, h0y3,
              h0y4, h0y5, h0y6, h0y7, h0y11, h0y14]
      · obtain hb3 | hb3 : F ≤ 4204 ∨ 4205 ≤ F := by omega
        · obtain hb4 | hb4 : y10 ≤ 198 ∨ 199 ≤ y10 := by omega
          · obtain hb5 | hb5 : y13 ≤ 9649 ∨ 9650 ≤ y13 := by omega
            · obtain hb6 | hb6 : y12 ≤ 6674 ∨ 6675 ≤ y12 := by omega
              · obtain hb7 | hb7 : y11 ≤ 0 ∨ 1 ≤ y11 := by omega
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb3, hb4, hb5, hb6, hb7, h0y2,
                    h0y3, h0y4, h0y5, h0y6, h0y7, h0y8]
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb0, hb3, hb4, hb7, h0y2,
                    h0y3, h0y4, h0y5, h0y6, h0y7, h0y8]
              · obtain hb7 | hb7 : y14 ≤ 0 ∨ 1 ≤ y14 := by omega
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hSTAR, hb3, hb4, hb6, hb7, h0y2, h0y3,
                    h0y4, h0y5, h0y6, h0y7, h0y8, h0y11]
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hSTAR, hb3, hb4, hb7, h0y2, h0y3,
                    h0y4, h0y5, h0y6, h0y7, h0y8, h0y11]
            · linarith only [hs, hE1, hE2, hEF, hF5U13, hSTAR, hb0, hb1, hb3, hb5, h0y2, h0y3,
                h0y4, h0y5, h0y6, h0y7, h0y8, h0y11, h0y14]
          · obtain hb5 | hb5 : y13 ≤ 9649 ∨ 9650 ≤ y13 := by omega
            · obtain hb6 | hb6 : y14 ≤ 0 ∨ 1 ≤ y14 := by omega
              · linarith only [hs, hE1, hE2, hEF, hF5U13, hb2, hb3, hb4, hb5, hb6, h0y2, h0y3,
                  h0y4, h0y5, h0y6, h0y7, h0y8, h0y11]
              · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb2, hb3, hb4, hb6, h0y2, h0y3,
                  h0y4, h0y5, h0y6, h0y7, h0y8, h0y11]
            · linarith only [hs, hE1, hE2, hEF, hF5U13, hb0, hb2, hb3, hb4, hb5, h0y2, h0y3, h0y4,
                h0y5, h0y6, h0y7, h0y8, h0y11, h0y14]
        · obtain hb4 | hb4 : y10 ≤ 198 ∨ 199 ≤ y10 := by omega
          · obtain hb5 | hb5 : y0 ≤ 280 ∨ 281 ≤ y0 := by omega
            · obtain hb6 | hb6 : y1 ≤ 0 ∨ 1 ≤ y1 := by omega
              · obtain hb7 | hb7 : y2 ≤ 0 ∨ 1 ≤ y2 := by omega
                · linarith only [hs, hE1, hE2, hEF, hC3, hSTAR, hb0, hb3, hb4, hb5, hb6, hb7, h0y4,
                    h0y5, h0y6, h0y7, h0y8, h0y11]
                · linarith only [hs, hE2, hEF, hC3, hSTAR, hb0, hb3, hb4, hb7, h0y1, h0y3, h0y4,
                    h0y5, h0y6, h0y7, h0y8, h0y11]
              · obtain hb7 | hb7 : y0 ≤ 279 ∨ 280 ≤ y0 := by omega
                · linarith only [hs, hE1, hE2, hEF, hC3, hSTAR, hb0, hb3, hb4, hb7, h0y2, h0y3,
                    h0y4, h0y5, h0y6, h0y7, h0y8, h0y11]
                · linarith only [hs, hE1, hE2, hC3, hSTAR, hb0, hb4, hb6, hb7, h0y2, h0y3, h0y4,
                    h0y5, h0y6, h0y7, h0y8, h0y11]
            · linarith only [hs, hE1, hE2, hC3, hSTAR, hb0, hb4, hb5, h0y1, h0y2, h0y3, h0y4, h0y5,
                h0y6, h0y7, h0y8, h0y11]
          · obtain hb5 | hb5 : y0 ≤ 280 ∨ 281 ≤ y0 := by omega
            · obtain hb6 | hb6 : y1 ≤ 0 ∨ 1 ≤ y1 := by omega
              · linarith only [hs, hE1, hE2, hEF, hC3, hb0, hb2, hb3, hb4, hb5, hb6, h0y3, h0y4,
                  h0y5, h0y6, h0y7, h0y8, h0y11]
              · linarith only [hs, hE2, hEF, hC3, hb0, hb2, hb3, hb4, hb6, h0y2, h0y3, h0y4, h0y5,
                  h0y6, h0y7, h0y8, h0y11]
            · linarith only [hs, hE1, hE2, hC3, hb0, hb2, hb4, hb5, h0y1, h0y2, h0y3, h0y4, h0y5,
                h0y6, h0y7, h0y8, h0y11]
    · obtain hb2 | hb2 : y0 ≤ 280 ∨ 281 ≤ y0 := by omega
      · obtain hb3 | hb3 : y1 ≤ 0 ∨ 1 ≤ y1 := by omega
        · obtain hb4 | hb4 : y2 ≤ 0 ∨ 1 ≤ y2 := by omega
          · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb0, hb1, hb2, hb3, hb4, h0y4, h0y5,
              h0y6, h0y7, h0y8, h0y9, h0y11]
          · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb0, hb1, hb4, h0y1, h0y3, h0y4, h0y5,
              h0y6, h0y7, h0y8, h0y9, h0y11]
        · obtain hb4 | hb4 : y0 ≤ 279 ∨ 280 ≤ y0 := by omega
          · obtain hb5 | hb5 : y1 ≤ 1 ∨ 2 ≤ y1 := by omega
            · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb0, hb1, hb4, hb5, h0y3, h0y4, h0y5,
                h0y6, h0y7, h0y8, h0y9, h0y11]
            · obtain hb6 | hb6 : y0 ≤ 278 ∨ 279 ≤ y0 := by omega
              · obtain hb7 | hb7 : y14 ≤ 0 ∨ 1 ≤ y14 := by omega
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hb0, hb1, hb6, hb7, h0y2, h0y3, h0y4,
                    h0y5, h0y6, h0y7, h0y8, h0y9, h0y11]
                · linarith only [hs, hE1, hE2, hEF, hF5U13, hC3, hb1, hb6, hb7, h0y2, h0y3, h0y4,
                    h0y5, h0y6, h0y7, h0y8, h0y9, h0y11]
              · linarith only [hs, hE1, hE2, hC3, hb0, hb1, hb5, hb6, h0y2, h0y3, h0y4, h0y5, h0y6,
                  h0y7, h0y8, h0y9, h0y11]
          · linarith only [hs, hE1, hE2, hC3, hb0, hb1, hb3, hb4, h0y2, h0y3, h0y4, h0y5, h0y6,
              h0y7, h0y8, h0y9, h0y11]
      · linarith only [hs, hE1, hE2, hC3, hb0, hb1, hb2, h0y1, h0y2, h0y3, h0y4, h0y5, h0y6, h0y7,
          h0y8, h0y9, h0y11]

/-- Every coil in `Q_15` has length at most `15962`. -/
theorem upper : CoilUpperBound 15 15962 := by
  intro m c hc
  by_cases hbig : 52 < m
  swap; · omega
  have heven : m % 2 = 0 := coil_even_length hc
  let G := CubeSubgraph.ofCoil hc
  have hcard : G.S.card = m := CubeSubgraph.ofCoil_card hc
  have hsn : G.isSnake = false := CubeSubgraph.ofCoil_isSnake hc
  have hyn : G.ym 15 = 0 := G.yn_eq_zero (by omega) (by simp [hsn, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (15 + 1), (G.ym k : Int)) =
      (2 ^ 15 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (15 + 1), (k : Int) * (G.ym k : Int)) -
      (13 : Int) * (G.S.card : Int) = 0 := by
    have h2 : ∑ k ∈ Finset.range (15 + 1), k * G.ym k = 13 * G.S.card + 0 := by
      simpa [hsn] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (15 + 1), (k : Int) * (G.ym k : Int)) =
        (13 : Int) * (G.S.card : Int) + 0 := by exact_mod_cast h2
    omega
  have hF5id := G.eightF5_identity (by omega) (by omega)
  have hC3 := G.c3_coil_sharp (by omega) hsn (by omega)
  have hstar_nat := zemor_c5_star_coil hc (by omega) (by omega)
  have hstar : ((G.S.card : Nat) : Int) ≤
      8 * ∑ k ∈ Finset.range (mStar 15 + 1), (k : Int) * (G.ym k : Int) := by
    rw [hcard]; exact_mod_cast hstar_nat
  have hF5 := G.f5_univ_p0_lower 13 (by omega) hyn
  have hF0 : (0 : Int) ≤ (G.eightF5 : Int) := Int.natCast_nonneg _
  simp only [hsn, Bool.false_eq_true, ↓reduceIte, cTop, mStar, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero,
    mul_zero] at hE1 hE2 hF5id hC3 hstar hF5
  push_cast at hE1 hE2 hF5id hC3 hstar hF5
  norm_num at hE1 hE2 hF5id hC3 hstar hF5
  have key := arith
    (m : Int) (G.ym 0 : Int) (G.ym 1 : Int) (G.ym 2 : Int) (G.ym 3 : Int) (G.ym 4 : Int)
    (G.ym 5 : Int) (G.ym 6 : Int) (G.ym 7 : Int) (G.ym 8 : Int) (G.ym 9 : Int) (G.ym 10 : Int)
    (G.ym 11 : Int) (G.ym 12 : Int) (G.ym 13 : Int) (G.ym 14 : Int) (G.eightF5 : Int)
    (by linarith only [hE1]) (by linarith only [hE2]) (by linarith only [hF5id])
    (by linarith only [hF5]) (by linarith only [hC3]) (by linarith only [hstar])
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  omega

end LeapsInBounds.Proofs.CoilShellILPFifteen
