import LeapsInBounds.Proofs.BookNearDiagonal.BookUpper
import LeapsInBounds.Proofs.BookNearDiagonal.Force
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Book Ramsey upper bounds by counting triangles, with a parity correction

Rousseau and Sheehan, [*On Ramsey numbers for books* (1978)](https://doi.org/10.1002/jgt.3190020110), show
`R(B_n, B_(n+1)) ≤ 4n + 3`.

This is the counting argument of `BookRamseyCount.counting` with one more observation. Suppose a coloring of `K_N`
has no red `B_(r+1)` and no blue `B_(b+1)`, and let `x` have red degree `d` and blue degree `t`. The red triangles
at `x` are counted twice when we sum, over the red neighbours `y` of `x`, the red triangles on the edge `xy`. So
the slack of `x` on red edges has the parity of `r d`, and on blue edges the parity of `b t`
(`Goodman.color_parity`). If `r d` or `b t` is odd, the slack of `x` is at least one. Adding this to the vertex
bound of `counting` handles the near-diagonal case, where the vertex term at `d = t = 2n + 1` equals the number of
ordered pairs of other vertices but `(n - 1)(2n + 1) + n(2n + 1)` is odd.
-/

namespace LeapsInBounds.Proofs.BookRamseyCountParity

open Goodman

/-- If every degree `d < N` gives a vertex term below `(N-2)(N-1)` plus the parity slack of `d`, every coloring of
`K_N` contains a red `B_(r+1)` or a blue `B_(b+1)`. -/
theorem countingParity (r b N : ℕ) (hN : 0 < N)
    (h : ∀ d < N, r * d + b * (N - 1 - d) + 3 * (d * (N - 1 - d)) + 1 ≤
      (N - 2) * (N - 1) + ((r * d) % 2 + (b * (N - 1 - d)) % 2)) :
    BookRamsey.UpperBound (r + 1) (b + 1) N := by
  apply BookUpper.toOfficial
  apply BookPortable.upper_of (r := r) (b := b)
  intro e sym cap
  let V := List.range N
  have nd : V.Nodup := List.nodup_range
  have len : V.length = N := List.length_range
  let scoreAt := fun x => r * degree V e x + b * codegree V e x +
    3 * (degree V e x * codegree V e x)
  let pairs := (N - 2) * (N - 1)
  have perVertex (x : ℕ) (hx : x ∈ V) : scoreAt x + 1 ≤ pairs + slack V e r b x := by
    obtain ⟨a, ha⟩ := color_parity sym hx cap true
    obtain ⟨z, hz⟩ := color_parity sym hx cap false
    change slackColor V e r b true x + 2 * a = r * degree V e x at ha
    change slackColor V e r b false x + 2 * z = b * codegree V e x at hz
    have split : slack V e r b x = slackColor V e r b true x + slackColor V e r b false x :=
      split_slack
    have sum := degrees (e := e) nd hx
    rw [len] at sum
    change r * degree V e x + b * codegree V e x + 3 * (degree V e x * codegree V e x) + 1 ≤
      (N - 2) * (N - 1) + slack V e r b x
    rw [split]
    generalize slackColor V e r b true x = s₁ at ha ⊢
    generalize slackColor V e r b false x = s₂ at hz ⊢
    generalize degree V e x = d at ha sum ⊢
    generalize codegree V e x = t at hz sum ⊢
    have hd : d < N := by omega
    have hc : N - 1 - d = t := by omega
    have := h d hd
    rw [hc] at this
    omega
  have totalBound : total V scoreAt + V.length ≤ pairs * V.length + total V (slack V e r b) := calc
    _ = total V (fun x => scoreAt x + 1) := by
      rw [Goodman.add V scoreAt (fun _ => 1), constant, Nat.one_mul]
    _ ≤ total V (fun x => pairs + slack V e r b x) := (tight_total V _ _ perVertex).1
    _ = _ := by rw [Goodman.add V (fun _ => pairs) (slack V e r b), constant]
  have count := deficit (V := V) nd sym cap
  rw [len] at count totalBound
  change (N - 2) * (N - 1) * N + total V (slack V e r b) = total V scoreAt at count
  have hp : pairs * N = (N - 2) * (N - 1) * N := rfl
  rw [hp] at totalBound
  generalize (N - 2) * (N - 1) * N = P at count totalBound
  omega

/-- The vertex bound of `countingParity` for `r = m`, `b = m + 1` and `N = 4m + 7`. -/
private theorem nearDiagonalScore (m d : ℕ) (hd : d < 4 * m + 7) :
    m * d + (m + 1) * (4 * m + 7 - 1 - d) + 3 * (d * (4 * m + 7 - 1 - d)) + 1 ≤
      (4 * m + 7 - 2) * (4 * m + 7 - 1) +
        ((m * d) % 2 + ((m + 1) * (4 * m + 7 - 1 - d)) % 2) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 4 * m + 6 - d := ⟨_, rfl⟩
  have e1 : 4 * m + 7 - 1 - d = t := by omega
  have e2 : 4 * m + 7 - 2 = 4 * m + 5 := by omega
  have e3 : 4 * m + 7 - 1 = 4 * m + 6 := by omega
  have sum : d + t = 4 * m + 6 := by omega
  rw [e1, e2, e3]
  rcases Nat.lt_trichotomy d (2 * m + 3) with lt | eq | gt
  · obtain ⟨k, rfl⟩ : ∃ k, t = d + 2 + k := ⟨t - d - 2, by omega⟩
    have hk : 2 * d + k = 4 * m + 4 := by omega
    have : m * d + (m + 1) * (d + 2 + k) + 3 * (d * (d + 2 + k)) + 1 ≤ (4 * m + 5) * (4 * m + 6) := by
      nlinarith
    exact le_trans this (Nat.le_add_right _ _)
  · subst eq
    have ht' : t = 2 * m + 3 := by omega
    subst ht'
    have tight : m * (2 * m + 3) + (m + 1) * (2 * m + 3) + 3 * ((2 * m + 3) * (2 * m + 3)) =
        (4 * m + 5) * (4 * m + 6) := by ring
    have odd : 1 ≤ (m * (2 * m + 3)) % 2 + ((m + 1) * (2 * m + 3)) % 2 := by
      rw [Nat.mul_mod, Nat.mul_mod (m + 1)]
      have h3 : (2 * m + 3) % 2 = 1 := by omega
      rw [h3]
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · have : (m + 1) % 2 = 1 := by omega
        rw [this]; simp
      · rw [h1]; simp
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, d = t + 2 + k := ⟨d - t - 2, by omega⟩
    have hk : 2 * t + k = 4 * m + 4 := by omega
    have : m * (t + 2 + k) + (m + 1) * t + 3 * ((t + 2 + k) * t) + 1 ≤ (4 * m + 5) * (4 * m + 6) := by
      nlinarith
    exact le_trans this (Nat.le_add_right _ _)

/-- Rousseau and Sheehan's near-diagonal bound: every graph on `4n + 3` vertices contains an `n`-page book or its
complement contains an `(n+1)`-page book. -/
theorem nearDiagonal (n : ℕ) (hn : 0 < n) : BookRamsey.UpperBound n (n + 1) (4 * n + 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN : 4 * (m + 1) + 3 = 4 * m + 7 := by ring
  rw [hN]
  exact countingParity m (m + 1) (4 * m + 7) (by omega) (fun d hd => nearDiagonalScore m d hd)

/-- `R(B_2, B_3) ≤ 11`. -/
theorem upper_2_3 : BookRamsey.UpperBound 2 3 11 := nearDiagonal 2 (by decide)

/-- `R(B_3, B_4) ≤ 15`. -/
theorem upper_3_4 : BookRamsey.UpperBound 3 4 15 := nearDiagonal 3 (by decide)

/-- `R(B_4, B_5) ≤ 19`. -/
theorem upper_4_5 : BookRamsey.UpperBound 4 5 19 := nearDiagonal 4 (by decide)

/-- `R(B_5, B_6) ≤ 23`. -/
theorem upper_5_6 : BookRamsey.UpperBound 5 6 23 := nearDiagonal 5 (by decide)

/-- `R(B_6, B_7) ≤ 27`. -/
theorem upper_6_7 : BookRamsey.UpperBound 6 7 27 := nearDiagonal 6 (by decide)

/-- `R(B_7, B_8) ≤ 31`. -/
theorem upper_7_8 : BookRamsey.UpperBound 7 8 31 := nearDiagonal 7 (by decide)

/-- `R(B_8, B_9) ≤ 35`. -/
theorem upper_8_9 : BookRamsey.UpperBound 8 9 35 := nearDiagonal 8 (by decide)

/-- `R(B_9, B_10) ≤ 39`. -/
theorem upper_9_10 : BookRamsey.UpperBound 9 10 39 := nearDiagonal 9 (by decide)

/-- `R(B_10, B_11) ≤ 43`. -/
theorem upper_10_11 : BookRamsey.UpperBound 10 11 43 := nearDiagonal 10 (by decide)

end LeapsInBounds.Proofs.BookRamseyCountParity
