module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.HypercubeShell
import LeapsInBounds.Proofs.HypercubeF1Cuts
import LeapsInBounds.Proofs.HypercubeStarCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# Coils in the 15-cube

A complement-shell LP dual certificate for `c(15) ≤ 15983`, in the same way as
`ShellLPBounds.coil_13_upper` and from the same lemmas: the shell identities
`shell_sum` and `shell_deg1`, the cut `c3_coil_sharp`, the star cut
`zemor_c5_star_coil`, and the empty-square cut `f5_coil_p0_lower` with
`t = 13`, rewritten with `eightF5_identity`. The multipliers are
`-1, 45, 10, 1, 2`; they give `859 m ≤ 13729792`, so `m ≤ 15983`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CoilShellLPFifteen

open LeapsInBounds.SnakeInTheBox LeapsInBounds.Proofs.HypercubeShell

/-- Every coil in `Q_15` has length at most `15983`. -/
theorem upper : CoilUpperBound 15 15983 := by
  intro m c hc
  by_cases hbig : 52 < m
  swap; · omega
  let G := CubeSubgraph.ofCoil hc
  have hcard : G.S.card = m := CubeSubgraph.ofCoil_card hc
  have hcoil : G.isSnake = false := CubeSubgraph.ofCoil_isSnake hc
  have hyn : G.ym 15 = 0 := G.yn_eq_zero (by omega) (by simp [hcoil, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (15 + 1), (G.ym k : Int)) =
      (2 ^ 15 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (15 + 1), (k : Int) * (G.ym k : Int)) -
      (13 : Int) * (G.S.card : Int) = 0 := by
    have h2 : ∑ k ∈ Finset.range (15 + 1), k * G.ym k = 13 * G.S.card + 0 := by
      simpa [hcoil] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (15 + 1), (k : Int) * (G.ym k : Int)) =
        (13 : Int) * (G.S.card : Int) + 0 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard,
    Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hcoil, Bool.false_eq_true, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE1 := congrArg (fun z : Int => (-1 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (45 : Int) * z) hE2
  have hcut0_raw := G.c3_coil_sharp (by omega) hcoil (by omega)
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 10)
  have hcut1_nat := zemor_c5_star_coil hc (by omega) (by omega)
  have hcut1 : (m : Int) ≤
      8 * ∑ k ∈ Finset.range (mStar 15 + 1), (k : Int) * (G.ym k : Int) := by
    exact_mod_cast hcut1_nat
  simp only [mStar, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add] at hcut1
  have hcut2_raw := G.f5_coil_p0_lower (by omega) hcoil (by omega) 13 (by omega) hyn
  rw [hF5id] at hcut2_raw
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut2_raw
  have hcut2 := Int.mul_le_mul_of_nonneg_left hcut2_raw (by decide : (0 : Int) ≤ 2)
  have hcomb := Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add
    (le_of_eq hscE1) (le_of_eq hscE2)) hcut0) hcut1) hcut2
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE1 hscE2 hcut0 hcut0_raw hcut1 hcut1_nat hcut2
    hcut2_raw
  norm_num at hcomb
  omega

end LeapsInBounds.Proofs.CoilShellLPFifteen
