module

public import LeapsInBounds.Statements.SnakeInTheBox
public import LeapsInBounds.Proofs.CoilEdgeLP
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Snakes: the shell LP with edges between shells

This is the snake version of `CoilEdgeLP`. For a snake (an induced path) `S ⊆ Q_n` with
`V = |S|` vertices, complement `Y` and endpoint set `E_0`, every `x ∈ Y` gets the charge
`W(x)` of `CoilEdgeLP` (`edgeCharge`), with a table `T`:
`W(x) = A + B s(x) + C 2r(x) + ∑_{i : flip x i ∈ Y} g(s(x), s(flip x i), φ(x, i)) - E s(x) [s(x) ≤ M*]`.

The vertices next to an endpoint escape some of the facts used for coils, so each vertex also
gets an endpoint budget
`β(x) = D ε₁(x) - D' ε₁(x) [s(x) = n-1] + D' ∑_{i : flip x i ∈ Y, s(flip x i) = n-1} ε₁(flip x i)
  + D₂ [x ∈ E_c]`,
where `ε₁(x)` is the number of endpoints adjacent to `x` and `E_c` is the set of `x ∈ Y_{n-2}`
with `ε₁(x) = 0`, `r(x) = 1` whose fourth square corner `yn2Corner x` is an endpoint.
Every vertex of `Y_{n-1}` has exactly one `Y`-neighbour, so the `D'` terms cancel in the sum
(`sum_nbr_eq`); with `∑_Y ε₁ = 2(n-1)` (`sum_eps1_Y`) and `|E_c| ≤ |E_0| = 2`
(`Ec_card_le_E0`) the budgets add up to at most `2(n-1) D + 2 D₂`.

`W(x) + β(x) ≥ 0` is reduced to a finite check of the table (`snakeCheck`), proved by
`decide +kernel`. An edge `x — w` with `w ∈ Y_{n-1}` and `ε₁(w) > 0` is *bad*; it brings at
least `D'` of budget to `x`, and a good edge into `Y_{n-1}` comes from an even shell
(`yn1_edge_balance`):
- `s ≤ n-3`: `ε₁(x) ≤ min(2, s)`, and with the local identity
  `2r + ∑_i (t_i + φ_i) + ε₁ + k = 2s + k²` (`k = n - s`) and `λ_s ≤ C` each of the `k` edge
  terms is checked separately (`s2all`);
- `s = n-2`: both `Y`-edges have the same `φ ∈ {0, 1}`, `2r = 2(n-2) + 2 - t_1 - t_2 - 2φ - ε₁`,
  `2r ≥ 2` if `ε₁ = 0`, and `2r = 2`, `φ = 0`, `ε₁ = 0` puts `x` into `E_c` (`s3all`);
- `s = n-1`: `φ = 0`, `2r = 2(n-1) - ε₁ - t`, and `t = n-1` needs `ε₁(x) > 0` or a bad edge
  (`yn1_nbr_ne_full`) (`s4all`);
- `s = n` does not occur.
Summing with `shell_sum`, `shell_deg1` (`∑ s = (n-2)V + 2`), `sum_twoR_Y` (`∑ 2r = 2V - 4`) and
the star cut `zemor_c5_star_snake` (`V ≤ 8 ∑_{k ≤ M*} k y_k + 7`) gives
`K V ≤ 8A 2^n + 16B - 32C + 7E + 16(n-1) D + 16 D₂` with `K = 8A - 8B(n-2) - 16C + E`.

The weight tables are integer roundings of dual solutions of the LP over shell sizes, edges
between shells and the endpoint budgets (found and proved by GitHub Copilot CLI for weiwenlan).
The shell LP is from Hashimoto 2026 and Byrnes, Harley and Spinu 2026, the star cut from
Zémor and Hashimoto, and the Lean framework (`HypercubeShell`, `HypercubeF1Cuts`,
`HypercubeStarCut`) from pinetail-a. The private lemmas `yn2_exists_pair`, `Yn2R1Data`,
`yn2_r1_data`, `yn2Corner`, `yn2Corner_eq` and `Ec_card_le_E0` below are copied unchanged from
`HypercubeF1Cuts` (by pinetail-a; the first three also appear in `HypercubeEdgeShell`),
because private declarations cannot be imported.
-/

namespace LeapsInBounds.Proofs.SnakeEdgeLP

open LeapsInBounds.Proofs.CoilEdgeLP

/-! ### Weight tables and the finite check (computable, checked by the kernel) -/

/-- A snake weight table: a coil table `T` and the endpoint budgets `D`, `D' = Dp`, `D₂`. -/
public structure STable where
  T : Table
  D : Int
  Dp : Int
  D2 : Int

/-- The right-hand side `8A 2^n + 16B - 32C + 7E + 16(n-1) D + 16 D₂`. -/
@[expose] public def STable.N (U : STable) (n : Nat) : Int :=
  8 * U.T.A * ((2 ^ n : Nat) : Int) + 16 * U.T.B - 32 * U.T.C + 7 * U.T.E +
    16 * ((n - 1 : Nat) : Int) * U.D + 16 * U.D2

@[expose] public def bI (b : Bool) : Int := if b then 1 else 0

/-- The facts about one `Y–Y` edge `x — w` of a long snake, with `s = s(x)`, `t = s(w)`,
`p = φ(x, i)` and `bad = (t = n-1 ∧ ε₁(w) > 0)`. -/
@[expose] public def sedgeOK (n s t p : Nat) (bad : Bool) : Bool :=
  decide ((bad = true → t = n - 1) ∧ (t = n - 1 → bad = false → s % 2 = 0) ∧
    n ≤ p + s + t + 1 ∧ p + s + 1 ≤ n ∧ p + t + 1 ≤ n)

@[expose] public def s2val (n : Nat) (U : STable) (s t p e : Nat) (bad : Bool) : Int :=
  ((n - s : Nat) : Int) * (U.T.g s t p - U.T.lamAt s * ((t : Int) + (p : Int)) + U.Dp * bI bad) +
    (U.T.A + U.T.B * (s : Int) +
      U.T.lamAt s * (2 * (s : Int) + ((n - s : Nat) : Int) * (((n - s : Nat) : Int) - 1) - (e : Int)) -
      U.T.star n s + U.D * (e : Int))

@[expose] public def s3pre (n t1 t2 p e : Nat) (b1 b2 : Bool) : Bool :=
  decide (t1 + t2 + 2 * p + e ≤ 2 * (n - 2) + 2 ∧
    (2 * (n - 2) + 2 - (t1 + t2 + 2 * p + e)) % 2 = 0 ∧
    (e = 0 → 2 ≤ 2 * (n - 2) + 2 - (t1 + t2 + 2 * p + e))) &&
    sedgeOK n (n - 2) t1 p b1 && sedgeOK n (n - 2) t2 p b2

@[expose] public def s3val (n : Nat) (U : STable) (t1 t2 p e : Nat) (b1 b2 : Bool) : Int :=
  U.T.A + U.T.B * ((n - 2 : Nat) : Int) +
    U.T.C * ((2 * (n - 2) + 2 - (t1 + t2 + 2 * p + e) : Nat) : Int) +
    U.T.g (n - 2) t1 p + U.T.g (n - 2) t2 p - U.T.star n (n - 2) + U.D * (e : Int) +
    U.Dp * (bI b1 + bI b2) +
    (if e = 0 ∧ 2 * (n - 2) + 2 - (t1 + t2 + 2 * p + e) = 2 ∧ p = 0 then U.D2 else 0)

@[expose] public def s4pre (n t e : Nat) (bad : Bool) : Bool :=
  decide (t + e ≤ 2 * (n - 1) ∧ (2 * (n - 1) - (t + e)) % 2 = 0 ∧
    ¬(t = n - 1 ∧ e = 0 ∧ bad = false)) && sedgeOK n (n - 1) t 0 bad

@[expose] public def s4val (n : Nat) (U : STable) (t e : Nat) (bad : Bool) : Int :=
  U.T.A + U.T.B * ((n - 1 : Nat) : Int) + U.T.C * ((2 * (n - 1) - (t + e) : Nat) : Int) +
    U.T.g (n - 1) t 0 - U.T.star n (n - 1) + (U.D - U.Dp) * (e : Int) + U.Dp * bI bad

@[expose] public def sbasicOK (n v : Nat) (U : STable) : Bool :=
  decide (7 ≤ n ∧ 4 * n ≤ v ∧ 0 ≤ U.T.E ∧ 0 ≤ U.Dp ∧ 0 ≤ U.D2 ∧ 0 < U.T.K n ∧
    U.N n < U.T.K n * ((v + 2 : Nat) : Int))

@[expose] public def s2all (n : Nat) (U : STable) : Bool :=
  (List.range (n - 2)).all fun s => (List.range 3).all fun e => !decide (e ≤ s) ||
    (List.range n).all fun t => [false, true].all fun bad => (List.range (n + 1)).all fun p =>
      !sedgeOK n s t p bad || decide (0 ≤ s2val n U s t p e bad)

@[expose] public def s3all (n : Nat) (U : STable) : Bool :=
  (List.range n).all fun t1 => (List.range n).all fun t2 => (List.range 2).all fun p =>
    (List.range 3).all fun e => [false, true].all fun b1 => [false, true].all fun b2 =>
      !s3pre n t1 t2 p e b1 b2 || decide (0 ≤ s3val n U t1 t2 p e b1 b2)

@[expose] public def s4all (n : Nat) (U : STable) : Bool :=
  (List.range n).all fun t => (List.range 3).all fun e => [false, true].all fun bad =>
    !s4pre n t e bad || decide (0 ≤ s4val n U t e bad)

/-- The whole finite check for `s(n) ≤ v`. -/
@[expose] public def snakeCheck (n v : Nat) (U : STable) : Bool :=
  sbasicOK n v U && lamOK n U.T && s2all n U && s3all n U && s4all n U

theorem bool_mem (b : Bool) : b ∈ [false, true] := by cases b <;> simp

theorem sbasicOK_spec {n v : Nat} {U : STable} (h : sbasicOK n v U = true) :
    7 ≤ n ∧ 4 * n ≤ v ∧ 0 ≤ U.T.E ∧ 0 ≤ U.Dp ∧ 0 ≤ U.D2 ∧ 0 < U.T.K n ∧
      U.N n < U.T.K n * ((v + 2 : Nat) : Int) :=
  of_decide_eq_true h

theorem s2all_spec {n : Nat} {U : STable} (h : s2all n U = true) (s : Nat) (hs : s < n - 2)
    (e : Nat) (he3 : e < 3) (hes : e ≤ s) (t : Nat) (ht : t < n) (bad : Bool)
    (p : Nat) (hp : p < n + 1) (hok : sedgeOK n s t p bad = true) :
    0 ≤ s2val n U s t p e bad := by
  have k1 := List.all_eq_true.mp h s (List.mem_range.mpr hs)
  have k2 := List.all_eq_true.mp k1 e (List.mem_range.mpr he3)
  simp only [hes, decide_true, Bool.not_true, Bool.false_or] at k2
  have k3 := List.all_eq_true.mp k2 t (List.mem_range.mpr ht)
  have k4 := List.all_eq_true.mp k3 bad (bool_mem bad)
  have k5 := List.all_eq_true.mp k4 p (List.mem_range.mpr hp)
  simpa [hok] using k5

theorem s3all_spec {n : Nat} {U : STable} (h : s3all n U = true) (t1 : Nat) (h1 : t1 < n)
    (t2 : Nat) (h2 : t2 < n) (p : Nat) (hp : p < 2) (e : Nat) (he : e < 3) (b1 b2 : Bool)
    (hpre : s3pre n t1 t2 p e b1 b2 = true) : 0 ≤ s3val n U t1 t2 p e b1 b2 := by
  have k1 := List.all_eq_true.mp h t1 (List.mem_range.mpr h1)
  have k2 := List.all_eq_true.mp k1 t2 (List.mem_range.mpr h2)
  have k3 := List.all_eq_true.mp k2 p (List.mem_range.mpr hp)
  have k4 := List.all_eq_true.mp k3 e (List.mem_range.mpr he)
  have k5 := List.all_eq_true.mp k4 b1 (bool_mem b1)
  have k6 := List.all_eq_true.mp k5 b2 (bool_mem b2)
  simpa [hpre] using k6

theorem s4all_spec {n : Nat} {U : STable} (h : s4all n U = true) (t : Nat) (ht : t < n)
    (e : Nat) (he : e < 3) (bad : Bool) (hpre : s4pre n t e bad = true) :
    0 ≤ s4val n U t e bad := by
  have k1 := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  have k2 := List.all_eq_true.mp k1 e (List.mem_range.mpr he)
  have k3 := List.all_eq_true.mp k2 bad (bool_mem bad)
  simpa [hpre] using k3

theorem snakeCheck_spec {n v : Nat} {U : STable} (h : snakeCheck n v U = true) :
    sbasicOK n v U = true ∧ lamOK n U.T = true ∧ s2all n U = true ∧ s3all n U = true ∧
      s4all n U = true := by
  simp only [snakeCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hb, hl⟩, h2⟩, h3⟩, h4⟩ := h
  exact ⟨hb, hl, h2, h3, h4⟩

/-- Averaging over the `k` edges at a vertex with `s ≤ n - 3`, with the endpoint term `e`. -/
theorem alg_snake {ι : Type*} (N : Finset ι) (k : Nat) (hk : N.card = k) (hkpos : 0 < k)
    (A B C lam st S tR e D Dp : Int) (gg bb tp : ι → Int) (hC : lam ≤ C) (htR : 0 ≤ tR)
    (hloc : tR + ∑ i ∈ N, tp i + e + (k : Int) = 2 * S + (k : Int) * (k : Int))
    (hterm : ∀ i ∈ N, 0 ≤ (k : Int) * (gg i - lam * tp i + Dp * bb i) +
      (A + B * S + lam * (2 * S + (k : Int) * ((k : Int) - 1) - e) - st + D * e)) :
    0 ≤ A + B * S + C * tR + ∑ i ∈ N, gg i + Dp * ∑ i ∈ N, bb i - st + D * e := by
  have hs := Finset.sum_nonneg hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, hk, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hkI : (0 : Int) < k := by exact_mod_cast hkpos
  have h3 : 0 ≤ (k : Int) * ((C - lam) * tR) :=
    mul_nonneg hkI.le (mul_nonneg (by linarith) htR)
  have hz : tR + ∑ i ∈ N, tp i + e + (k : Int) - 2 * S - (k : Int) * (k : Int) = 0 := by linarith
  have heq : (k : Int) * (A + B * S + C * tR + ∑ i ∈ N, gg i + Dp * ∑ i ∈ N, bb i - st + D * e) =
      ((k : Int) * (∑ i ∈ N, gg i - lam * ∑ i ∈ N, tp i + Dp * ∑ i ∈ N, bb i) +
        (k : Int) * (A + B * S + lam * (2 * S + (k : Int) * ((k : Int) - 1) - e) - st + D * e)) +
      (k : Int) * ((C - lam) * tR) +
      ((k : Int) * lam) * (tR + ∑ i ∈ N, tp i + e + (k : Int) - 2 * S - (k : Int) * (k : Int)) := by
    ring
  rw [hz, mul_zero, add_zero] at heq
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_pos_of_neg hkI hneg
  linarith

end LeapsInBounds.Proofs.SnakeEdgeLP

/-! ### Lemmas copied from `HypercubeF1Cuts` (pinetail-a) -/

namespace LeapsInBounds.Proofs.HypercubeShell

open SnakeInTheBox Finset LeapsInBounds.Proofs.CoilEdgeLP LeapsInBounds.Proofs.SnakeEdgeLP
open scoped Classical

namespace CubeSubgraph

variable {n : Nat} (G : CubeSubgraph n)

/-- Copied from `HypercubeF1Cuts` (pinetail-a). -/
private lemma yn2_exists_pair (hn : 2 ≤ n) {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2)) :
    ∃ p q : Fin n, p ≠ q ∧ flip x p ∈ G.Y ∧ flip x q ∈ G.Y ∧
      ∀ k : Fin n, k ≠ p → k ≠ q → flip x k ∈ G.S := by
  have hxs : G.sDeg x = n - 2 := (Finset.mem_filter.mp hx).2
  have hsy := G.sDeg_add_yDeg x
  have hy2 : (Finset.univ.filter fun i : Fin n => flip x i ∈ G.Y).card = 2 := by
    change G.yDeg x = 2; omega
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hy2
  refine ⟨p, q, hpq, ?_, ?_, ?_⟩
  · have : p ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  · have : q ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  · intro k hkp hkq
    by_contra hnot
    have : k ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.mem_Y.mpr hnot⟩
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> [exact hkp rfl; exact hkq rfl]

/-- Detailed local structure of `x ∈ Y_{n-2}` with `ε_1(x) = 0` and `twoR x = 2`. -/
private structure Yn2R1Data (x : Fin n → Bool) where
  p : Fin n
  q : Fin n
  i0 : Fin n
  j0 : Fin n
  hpq : p ≠ q
  hi0j0 : i0 ≠ j0
  hi0p : i0 ≠ p
  hi0q : i0 ≠ q
  hj0p : j0 ≠ p
  hj0q : j0 ≠ q
  haY : flip x p ∈ G.Y
  hbY : flip x q ∈ G.Y
  hallS : ∀ k : Fin n, k ≠ p → k ≠ q → flip x k ∈ G.S
  hpairS : flip (flip x i0) j0 ∈ G.S
  hpairUniq : ∀ k l : Fin n, k ≠ l → flip x k ∈ G.S → flip x l ∈ G.S →
    flip (flip x k) l ∈ G.S → (k = i0 ∧ l = j0) ∨ (k = j0 ∧ l = i0)
  hotherAB : ∀ k : Fin n, k ≠ p → k ≠ q → k ≠ i0 → k ≠ j0 →
    flip (flip x p) k ∈ G.S ∧ flip (flip x q) k ∈ G.S ∧ flip (flip (flip x p) q) k ∈ G.Y
  hi0_xor : (flip (flip x p) i0 ∈ G.S ∧ flip (flip x q) i0 ∈ G.Y) ∨
            (flip (flip x p) i0 ∈ G.Y ∧ flip (flip x q) i0 ∈ G.S)
  hj0_xor : (flip (flip x p) j0 ∈ G.S ∧ flip (flip x q) j0 ∈ G.Y) ∨
            (flip (flip x p) j0 ∈ G.Y ∧ flip (flip x q) j0 ∈ G.S)
  hc_not_int : flip (flip x p) q ∉ G.S \ G.E0

/-- Construct `Yn2R1Data` for any `x ∈ Y_{n-2}` with `ε_1(x) = 0`, `twoR x = 2`, `8 < |S|`. -/
private lemma yn2_r1_data (hn : 2 ≤ n) (h8 : 8 < G.S.card) {x : Fin n → Bool}
    (hx : x ∈ G.Ym (n - 2)) (heps : G.eps1 x = 0) (hr1 : G.twoR x = 2) :
    Nonempty (G.Yn2R1Data x) := by
  have hxS : x ∉ G.S := G.mem_Y.mp (Finset.mem_filter.mp hx).1
  obtain ⟨p, q, hpq, haY, hbY, hallS⟩ := G.yn2_exists_pair (by omega) hx
  have hnoE0X : ∀ i : Fin n, flip x i ∉ G.E0 := by
    intro i hE
    have hpos : 0 < G.eps1 x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
    omega
  -- Extract the unique unordered pair {i0, j0} from twoR x = 2
  let Pset := Finset.univ.filter fun r : Fin n × Fin n =>
    r.1 ≠ r.2 ∧ flip x r.1 ∈ G.S ∧ flip x r.2 ∈ G.S ∧ flip (flip x r.1) r.2 ∈ G.S
  have hPcard : Pset.card = 2 := hr1
  obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < Pset.card)
  have hr0' := (Finset.mem_filter.mp hr0).2
  let i0 := r0.1
  let j0 := r0.2
  have hi0j0 : i0 ≠ j0 := hr0'.1
  have hr0_sym : (j0, i0) ∈ Pset := by
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi0j0.symm, hr0'.2.2.1, hr0'.2.1, by rw [flip_comm]; exact hr0'.2.2.2⟩
  have hPeq : Pset = {(i0, j0), (j0, i0)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> [exact hr0; exact hr0_sym]
    · rw [Finset.card_pair (fun h => hi0j0 (congrArg Prod.fst h)), hPcard]
  have hi0p : i0 ≠ p := fun h => by subst h; exact (G.mem_Y.mp haY) hr0'.2.1
  have hi0q : i0 ≠ q := fun h => by subst h; exact (G.mem_Y.mp hbY) hr0'.2.1
  have hj0p : j0 ≠ p := fun h => by subst h; exact (G.mem_Y.mp haY) hr0'.2.2.1
  have hj0q : j0 ≠ q := fun h => by subst h; exact (G.mem_Y.mp hbY) hr0'.2.2.1
  have hpairUniq : ∀ k l : Fin n, k ≠ l → flip x k ∈ G.S → flip x l ∈ G.S →
      flip (flip x k) l ∈ G.S → (k = i0 ∧ l = j0) ∨ (k = j0 ∧ l = i0) := by
    intro k l hkl hk hl hklS
    have hmem : (k, l) ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl, hk, hl, hklS⟩
    rw [hPeq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> [exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩;
      exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩]
  -- For k ∉ {p, q, i0, j0}: both flip a k and flip b k are in S, and flip c k ∈ Y
  have hotherAB : ∀ k : Fin n, k ≠ p → k ≠ q → k ≠ i0 → k ≠ j0 →
      flip (flip x p) k ∈ G.S ∧ flip (flip x q) k ∈ G.S ∧ flip (flip (flip x p) q) k ∈ G.Y := by
    intro k hkp hkq hki hkj
    have hkS : flip x k ∈ G.S := hallS k hkp hkq
    have hsub : (Finset.univ.filter fun l : Fin n => flip (flip x k) l ∈ G.S) ⊆ {p, q} := by
      intro l hl
      have hlS := (Finset.mem_filter.mp hl).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      by_cases hlk : l = k
      · subst hlk; rw [flip_self] at hlS; exact hxS hlS
      · rcases hpairUniq k l (fun h => hlk h.symm) hkS (hallS l hnot.1 hnot.2) hlS with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hki rfl
        · exact hkj rfl
    have hdeg := G.sDeg_of_mem_S hkS
    simp only [hnoE0X k, ↓reduceIte] at hdeg
    have heq : (Finset.univ.filter fun l : Fin n => flip (flip x k) l ∈ G.S) = {p, q} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq]; exact le_of_eq hdeg.symm)
    have hpk : flip (flip x p) k ∈ G.S := by
      have : p ∈ Finset.univ.filter (fun l : Fin n => flip (flip x k) l ∈ G.S) := by rw [heq]; simp
      rw [flip_comm]; exact (Finset.mem_filter.mp this).2
    have hqk : flip (flip x q) k ∈ G.S := by
      have : q ∈ Finset.univ.filter (fun l : Fin n => flip (flip x k) l ∈ G.S) := by rw [heq]; simp
      rw [flip_comm]; exact (Finset.mem_filter.mp this).2
    have hck : flip (flip (flip x p) q) k ∈ G.Y := by
      apply G.mem_Y.mpr
      have h := G.no_four_cycle (by omega) hpq hkS (by rw [flip_comm]; exact hpk) (by rw [flip_comm]; exact hqk)
      simpa [flip_comm] using h
    exact ⟨hpk, hqk, hck⟩
  -- Helper for i0 and j0: flip x m has deg 2, already has neighbor flip (flip x m) m', so exactly one of {p, q}
  have hpair_xor : ∀ m m' : Fin n, (m = i0 ∧ m' = j0) ∨ (m = j0 ∧ m' = i0) →
      (flip (flip x p) m ∈ G.S ∧ flip (flip x q) m ∈ G.Y) ∨
      (flip (flip x p) m ∈ G.Y ∧ flip (flip x q) m ∈ G.S) := by
    intro m m' hmm'
    have hmp : m ≠ p := by rcases hmm' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hmq : m ≠ q := by rcases hmm' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hmne : m ≠ m' := by rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hi0j0; exact hi0j0.symm]
    have hmS : flip x m ∈ G.S := hallS m hmp hmq
    have hmm'S : flip (flip x m) m' ∈ G.S := by
      rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr0'.2.2.2
      · rw [flip_comm]; exact hr0'.2.2.2
    have hsub : (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S) ⊆ {m', p, q} := by
      intro l hl
      have hlS := (Finset.mem_filter.mp hl).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      by_cases hlm : l = m
      · subst hlm; rw [flip_self] at hlS; exact hxS hlS
      · rcases hpairUniq m l (fun h => hlm h.symm) hmS (hallS l hnot.2.1 hnot.2.2) hlS with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot.1 h2
          · exact hi0j0 h1.symm
        · rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hi0j0 h1
          · exact hnot.1 h2
    have hdeg := G.sDeg_of_mem_S hmS
    simp only [hnoE0X m, ↓reduceIte] at hdeg
    have hm'In : m' ∈ Finset.univ.filter (fun l : Fin n => flip (flip x m) l ∈ G.S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmm'S⟩
    have her : ((Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m').card = 1 := by
      have := Finset.card_erase_add_one hm'In; change (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).card = 2 at hdeg; omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp her
    have hrIn : r ∈ (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m' := by rw [hr]; simp
    have hr_sub : r ∈ ({m', p, q} : Finset _) := hsub (Finset.mem_erase.mp hrIn).2
    have hr_nem' : r ≠ m' := (Finset.mem_erase.mp hrIn).1
    have hrS : flip (flip x m) r ∈ G.S := (Finset.mem_filter.mp (Finset.mem_erase.mp hrIn).2).2
    simp only [Finset.mem_insert, Finset.mem_singleton, hr_nem', false_or] at hr_sub
    rcases hr_sub with rfl | rfl
    · left
      refine ⟨by rw [flip_comm]; exact hrS, G.mem_Y.mpr (fun hqS => ?_)⟩
      have hqm' : q ≠ m' := by rcases hmm' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hj0q.symm; exact hi0q.symm]
      have hqIn : q ∈ (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m' :=
        Finset.mem_erase.mpr ⟨hqm', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [flip_comm]; exact hqS⟩⟩
      rw [hr, Finset.mem_singleton] at hqIn
      exact hpq hqIn.symm
    · right
      refine ⟨G.mem_Y.mpr (fun hpS => ?_), by rw [flip_comm]; exact hrS⟩
      have hpm' : p ≠ m' := by rcases hmm' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hj0p.symm; exact hi0p.symm]
      have hpIn : p ∈ (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m' :=
        Finset.mem_erase.mpr ⟨hpm', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [flip_comm]; exact hpS⟩⟩
      rw [hr, Finset.mem_singleton] at hpIn
      exact hpq hpIn
  have hi0_xor := hpair_xor i0 j0 (Or.inl ⟨rfl, rfl⟩)
  have hj0_xor := hpair_xor j0 i0 (Or.inr ⟨rfl, rfl⟩)
  -- 8-cycle trap: c = flip (flip x p) q cannot lie in S \ E0!
  have hc_not_int : flip (flip x p) q ∉ G.S \ G.E0 := by
    intro hcMem
    let c := flip (flip x p) q
    have hcS : c ∈ G.S := (Finset.mem_sdiff.mp hcMem).1
    have hcE0 : c ∉ G.E0 := (Finset.mem_sdiff.mp hcMem).2
    -- Every neighbor of c in S must be flip c i0 or flip c j0
    have hcSub : (Finset.univ.filter fun l : Fin n => flip c l ∈ G.S) ⊆ {i0, j0} := by
      intro l hl
      have hlS := (Finset.mem_filter.mp hl).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      by_cases hlp : l = p
      · rw [hlp] at hlS; rw [show flip c p = flip x q by simp [c, flip_comm, flip_self]] at hlS
        exact (G.mem_Y.mp hbY) hlS
      · by_cases hlq : l = q
        · rw [hlq] at hlS; rw [show flip c q = flip x p by simp [c, flip_self]] at hlS
          exact (G.mem_Y.mp haY) hlS
        · exact (G.mem_Y.mp (hotherAB l hlp hlq hnot.1 hnot.2).2.2) hlS
    have hcDeg := G.sDeg_of_mem_S hcS
    simp only [hcE0, ↓reduceIte] at hcDeg
    have hcEq : (Finset.univ.filter fun l : Fin n => flip c l ∈ G.S) = {i0, j0} :=
      Finset.eq_of_subset_of_card_le hcSub (by rw [Finset.card_pair hi0j0]; exact le_of_eq hcDeg.symm)
    have hci0 : flip c i0 ∈ G.S := by
      have : i0 ∈ Finset.univ.filter (fun l : Fin n => flip c l ∈ G.S) := by rw [hcEq]; simp
      exact (Finset.mem_filter.mp this).2
    have hcj0 : flip c j0 ∈ G.S := by
      have : j0 ∈ Finset.univ.filter (fun l : Fin n => flip c l ∈ G.S) := by rw [hcEq]; simp
      exact (Finset.mem_filter.mp this).2
    -- Pick w0 ∈ {flip a i0, flip b i0} ∩ S and w2 ∈ {flip a j0, flip b j0} ∩ S
    let r1 : Fin n := if flip (flip x p) i0 ∈ G.S then p else q
    let r2 : Fin n := if flip (flip x p) j0 ∈ G.S then p else q
    let r1' : Fin n := if flip (flip x p) i0 ∈ G.S then q else p
    let r2' : Fin n := if flip (flip x p) j0 ∈ G.S then q else p
    have hw0S : flip (flip x r1) i0 ∈ G.S := by
      rcases hi0_xor with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp [r1, h1]
      · have hnot : flip (flip x p) i0 ∉ G.S := G.mem_Y.mp h1
        simp [r1, hnot, h2]
    have hw2S : flip (flip x r2) j0 ∈ G.S := by
      rcases hj0_xor with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp [r2, h1]
      · have hnot : flip (flip x p) j0 ∉ G.S := G.mem_Y.mp h1
        simp [r2, hnot, h2]
    have hc_r1 : flip (flip (flip x r1) i0) r1' = flip c i0 := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp only [r1, r1', c, h, ↓reduceIte]
      · rw [flip_comm (flip x p) i0 q]
      · rw [flip_comm (flip x q) i0 p, flip_comm x q p]
    have hc_r2 : flip (flip (flip x r2) j0) r2' = flip c j0 := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp only [r2, r2', c, h, ↓reduceIte]
      · rw [flip_comm (flip x p) j0 q]
      · rw [flip_comm (flip x q) j0 p, flip_comm x q p]
    have hr1_ne_r1' : r1 ≠ r1' := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp [r1, r1', h, hpq, hpq.symm]
    have hr2_ne_r2' : r2 ≠ r2' := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp [r2, r2', h, hpq, hpq.symm]
    have hr1_ne_j0 : r1 ≠ j0 := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp [r1, h, hj0p.symm, hj0q.symm]
    have hr2_ne_i0 : r2 ≠ i0 := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp [r2, h, hi0p.symm, hi0q.symm]
    have hr1'_ne_i0 : r1' ≠ i0 := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp [r1', h, hi0p.symm, hi0q.symm]
    have hr2'_ne_j0 : r2' ≠ j0 := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp [r2', h, hj0p.symm, hj0q.symm]
    -- The 8-cycle T
    let v0 := flip x i0
    let v1 := flip (flip x i0) j0
    let v2 := flip x j0
    let w0 := flip (flip x r1) i0
    let w2 := flip (flip x r2) j0
    let u0 := flip c i0
    let u2 := flip c j0
    let T : Finset (Fin n → Bool) := {v0, v1, v2, w0, w2, u0, u2, c}
    have hTS : T ⊆ G.S := by
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hr0'.2.1
      · exact hr0'.2.2.2
      · exact hr0'.2.2.1
      · exact hw0S
      · exact hw2S
      · exact hci0
      · exact hcj0
      · exact hcS
    have hTne : T.Nonempty := ⟨v0, by simp [T]⟩
    have hTcard : T.card ≤ 8 := by
      have h1 := Finset.card_insert_le v0 ({v1, v2, w0, w2, u0, u2, c} : Finset _)
      have h2 := Finset.card_insert_le v1 ({v2, w0, w2, u0, u2, c} : Finset _)
      have h3 := Finset.card_insert_le v2 ({w0, w2, u0, u2, c} : Finset _)
      have h4 := Finset.card_insert_le w0 ({w2, u0, u2, c} : Finset _)
      have h5 := Finset.card_insert_le w2 ({u0, u2, c} : Finset _)
      have h6 := Finset.card_insert_le u0 ({u2, c} : Finset _)
      have h7 := Finset.card_insert_le u2 ({c} : Finset _)
      simp only [Finset.card_singleton] at h7
      change T.card ≤ _ at h1
      omega
    have hTclosed : ∀ z ∈ T, ∀ y ∈ G.S, Adj z y → y ∈ T := by
      intro z hz y hy hadj
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz | hz | hz | hz | hz | hz
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hr0'.2.1 (a := v1) (b := w0) (by simp [T]) (by simp [T])
          (fun h => hr1_ne_j0 (flip_inj_coord (by simpa [v1, w0, flip_comm] using h)).symm)
          (adj_flip v0 j0) (by rw [show w0 = flip v0 r1 from flip_comm x r1 i0]; exact adj_flip v0 r1) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hr0'.2.2.2 (a := v0) (b := v2) (by simp [T]) (by simp [T])
          (fun h => hi0j0 (flip_inj_coord h))
          (adj_symm.mpr (adj_flip v0 j0)) (by change Adj v1 v2; rw [show v1 = flip v2 i0 from flip_comm x i0 j0]; exact adj_symm.mpr (adj_flip v2 i0)) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hr0'.2.2.1 (a := v1) (b := w2) (by simp [T]) (by simp [T])
          (fun h => hr2_ne_i0 (flip_inj_coord (by have h1 : v1 = flip v2 i0 := flip_comm x i0 j0; have h2 : w2 = flip v2 r2 := flip_comm x r2 j0; rw [h1, h2] at h; exact h)).symm)
          (by rw [show v1 = flip v2 i0 from flip_comm x i0 j0]; exact adj_flip v2 i0)
          (by rw [show w2 = flip v2 r2 from flip_comm x r2 j0]; exact adj_flip v2 r2) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hw0S (a := v0) (b := u0) (by simp [T]) (by simp [T])
          (fun h => hr1_ne_r1' (flip_inj_coord (by
            have h1 : v0 = flip w0 r1 := by simp [v0, w0, flip_comm, flip_self]
            have h2 : u0 = flip w0 r1' := hc_r1.symm
            rw [h1, h2] at h; exact h)))
          (by rw [show v0 = flip w0 r1 by simp [v0, w0, flip_comm, flip_self]]; exact adj_flip w0 r1)
          (by rw [show u0 = flip w0 r1' from hc_r1.symm]; exact adj_flip w0 r1') y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hw2S (a := v2) (b := u2) (by simp [T]) (by simp [T])
          (fun h => hr2_ne_r2' (flip_inj_coord (by
            have h1 : v2 = flip w2 r2 := by simp [v2, w2, flip_comm, flip_self]
            have h2 : u2 = flip w2 r2' := hc_r2.symm
            rw [h1, h2] at h; exact h)))
          (by rw [show v2 = flip w2 r2 by simp [v2, w2, flip_comm, flip_self]]; exact adj_flip w2 r2)
          (by rw [show u2 = flip w2 r2' from hc_r2.symm]; exact adj_flip w2 r2') y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hci0 (a := w0) (b := c) (by simp [T]) (by simp [T])
          (fun h => hr1'_ne_i0 (flip_inj_coord (by
            have h1 : w0 = flip u0 r1' := by change w0 = flip (flip c i0) r1'; rw [← hc_r1, flip_self]
            have h2 : c = flip u0 i0 := (flip_self c i0).symm
            rw [h1, h2] at h; exact h)))
          (by change Adj u0 w0; rw [show w0 = flip u0 r1' by change w0 = flip (flip c i0) r1'; rw [← hc_r1, flip_self]]; exact adj_flip u0 r1')
          (adj_symm.mpr (adj_flip c i0)) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hcj0 (a := w2) (b := c) (by simp [T]) (by simp [T])
          (fun h => hr2'_ne_j0 (flip_inj_coord (by
            have h1 : w2 = flip u2 r2' := by change w2 = flip (flip c j0) r2'; rw [← hc_r2, flip_self]
            have h2 : c = flip u2 j0 := (flip_self c j0).symm
            rw [h1, h2] at h; exact h)))
          (by change Adj u2 w2; rw [show w2 = flip u2 r2' by change w2 = flip (flip c j0) r2'; rw [← hc_r2, flip_self]]; exact adj_flip u2 r2')
          (adj_symm.mpr (adj_flip c j0)) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hcS (a := u0) (b := u2) (by simp [T]) (by simp [T])
          (fun h => hi0j0 (flip_inj_coord h))
          (adj_flip c i0) (adj_flip c j0) y hy hadj
    have hTeq := G.connected T hTS hTne hTclosed
    rw [hTeq] at hTcard
    omega
  exact ⟨⟨p, q, i0, j0, hpq, hi0j0, hi0p, hi0q, hj0p, hj0q, haY, hbY, hallS, hr0'.2.2.2,
    hpairUniq, hotherAB, hi0_xor, hj0_xor, hc_not_int⟩⟩

/-- Canonical fourth square corner `c(x)` for `x ∈ Y_{n-2}` (defined via `yn2_exists_pair`). -/
private noncomputable def yn2Corner (hn : 2 ≤ n) (x : Fin n → Bool) : Fin n → Bool :=
  if h : x ∈ G.Ym (n - 2) then
    let p := Classical.choose (G.yn2_exists_pair hn h)
    let q := Classical.choose (Classical.choose_spec (G.yn2_exists_pair hn h))
    flip (flip x p) q
  else x

/-- `yn2Corner x` agrees with `flip (flip x d.p) d.q` for any `d : Yn2R1Data x`. -/
private lemma yn2Corner_eq (hn : 2 ≤ n) {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2)) (d : G.Yn2R1Data x) :
    G.yn2Corner hn x = flip (flip x d.p) d.q := by
  simp only [yn2Corner, hx, ↓reduceDIte]
  set p' := Classical.choose (G.yn2_exists_pair (by omega) hx)
  set q' := Classical.choose (Classical.choose_spec (G.yn2_exists_pair (by omega) hx))
  have hspec := Classical.choose_spec (Classical.choose_spec (G.yn2_exists_pair (by omega) hx))
  have hp' : p' = d.p ∨ p' = d.q := by
    by_contra hnot; push Not at hnot
    exact (G.mem_Y.mp hspec.2.1) (d.hallS p' hnot.1 hnot.2)
  have hq' : q' = d.p ∨ q' = d.q := by
    by_contra hnot; push Not at hnot
    exact (G.mem_Y.mp hspec.2.2.1) (d.hallS q' hnot.1 hnot.2)
  rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq'
  · exact absurd (hp'.trans hq'.symm) hspec.1
  · simp only [p', q', hp', hq']
  · simp only [p', q', hp', hq', flip_comm]
  · exact absurd (hp'.trans hq'.symm) hspec.1

/-- `|Ec| ≤ |E0|` where `Ec = {x ∈ Y_{n-2} | ε_1(x) = 0 ∧ twoR x = 2 ∧ yn2Corner x ∈ E_0}`. -/
private lemma Ec_card_le_E0 (hn : 2 ≤ n) (h8 : 8 < G.S.card) :
    ((G.Ym (n - 2)).filter fun x => G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner (by omega) x ∈ G.E0).card ≤ G.E0.card := by
  let Ec := (G.Ym (n - 2)).filter fun x => G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner (by omega) x ∈ G.E0
  have himg : Ec.image (G.yn2Corner (by omega)) ⊆ G.E0 := by
    intro e he; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hx).2.2.2
  -- Show yn2Corner is injective on Ec: for e = yn2Corner x ∈ E0, x is uniquely determined by e!
  have hinj : Set.InjOn (G.yn2Corner (by omega)) Ec := by
    intro x₁ hx₁ x₂ hx₂ heq
    set e := G.yn2Corner (by omega) x₁
    have heE0 : e ∈ G.E0 := (Finset.mem_filter.mp hx₁).2.2.2
    have heS : e ∈ G.S := G.E0_sub heE0
    have hdegE : (Finset.univ.filter fun r : Fin n => flip e r ∈ G.S).card = 1 := by
      have := G.sDeg_of_mem_S heS; simp only [heE0, ↓reduceIte] at this; exact this
    obtain ⟨r1, hr1_eq⟩ := Finset.card_eq_one.mp hdegE
    have hr1S : flip e r1 ∈ G.S := by
      have : r1 ∈ Finset.univ.filter (fun r : Fin n => flip e r ∈ G.S) := by rw [hr1_eq]; simp
      exact (Finset.mem_filter.mp this).2
    -- For ANY x ∈ Ec with yn2Corner x = e, reconstruct x = flip (w_of e) r1 where w_of e is unique!
    have hdet : ∀ x ∈ Ec, G.yn2Corner (by omega) x = e →
        ∃ w : Fin n → Bool, w ∈ G.S ∧ Adj (flip e r1) w ∧ w ≠ e ∧
          flip x r1 ∈ G.S ∧ Adj w (flip x r1) ∧ flip x r1 ≠ flip e r1 := by
      intro x hx hce
      have hx' := Finset.mem_filter.mp hx
      obtain ⟨d⟩ := G.yn2_r1_data (by omega) h8 hx'.1 hx'.2.1 hx'.2.2.1
      have he_eq : flip (flip x d.p) d.q = e := (G.yn2Corner_eq (by omega) hx'.1 d).symm.trans hce
      -- r1 must be i0 or j0
      have hr1_mem : r1 = d.i0 ∨ r1 = d.j0 := by
        by_contra hnot; push Not at hnot
        by_cases hp : r1 = d.p
        · subst hp
          have : flip e d.p = flip x d.q := by rw [← he_eq, flip_comm (flip x d.p) d.q d.p, flip_self]
          rw [this] at hr1S; exact (G.mem_Y.mp d.hbY) hr1S
        · by_cases hq : r1 = d.q
          · subst hq
            have : flip e d.q = flip x d.p := by rw [← he_eq, flip_self]
            rw [this] at hr1S; exact (G.mem_Y.mp d.haY) hr1S
          · exact (G.mem_Y.mp (d.hotherAB r1 hp hq hnot.1 hnot.2).2.2) (he_eq.symm ▸ hr1S)
      have hxor : (flip (flip x d.p) r1 ∈ G.S ∧ flip (flip x d.q) r1 ∈ G.Y) ∨
                  (flip (flip x d.p) r1 ∈ G.Y ∧ flip (flip x d.q) r1 ∈ G.S) := by
        rcases hr1_mem with rfl | rfl <;> [exact d.hi0_xor; exact d.hj0_xor]
      have hr1p : r1 ≠ d.p := by rcases hr1_mem with rfl | rfl <;> [exact d.hi0p; exact d.hj0p]
      have hr1q : r1 ≠ d.q := by rcases hr1_mem with rfl | rfl <;> [exact d.hi0q; exact d.hj0q]
      rcases hxor with ⟨hpS, _⟩ | ⟨_, hqS⟩
      · refine ⟨flip (flip x d.p) r1, hpS, ?_, ?_, d.hallS r1 hr1p hr1q, ?_, ?_⟩
        · have : flip (flip e r1) d.q = flip (flip x d.p) r1 := by
            rw [← he_eq, flip_comm (flip (flip x d.p) d.q) r1 d.q, flip_self]
          rw [← this]; exact adj_flip _ d.q
        · intro h
          have : flip (flip x d.p) r1 = flip (flip x d.p) d.q := h.trans he_eq.symm
          exact hr1q (flip_inj_coord this)
        · rw [flip_comm]; exact adj_symm.mpr (adj_flip _ d.p)
        · intro h
          have : flip (flip x r1) d.p = flip (flip (flip x r1) d.p) d.q := by
            have h1 : flip e r1 = flip (flip (flip x r1) d.p) d.q := by
              rw [← he_eq]; funext k; simp only [flip]; by_cases k = d.p <;> by_cases k = d.q <;> by_cases k = r1 <;> simp_all
            have h2 : flip x r1 = flip (flip (flip x r1) d.p) d.q := h.trans h1
            have := congrFun h2 d.p
            simp [flip, d.hpq] at this
          exact flip_ne_self _ d.q this.symm
      · refine ⟨flip (flip x d.q) r1, hqS, ?_, ?_, d.hallS r1 hr1p hr1q, ?_, ?_⟩
        · have : flip (flip e r1) d.p = flip (flip x d.q) r1 := by
            rw [← he_eq]; funext k; simp only [flip]; by_cases k = d.p <;> by_cases k = d.q <;> by_cases k = r1 <;> simp_all
          rw [← this]; exact adj_flip _ d.p
        · intro h
          have : flip (flip x d.q) r1 = flip (flip x d.q) d.p := by rw [h, ← he_eq, flip_comm]
          exact hr1p (flip_inj_coord this)
        · rw [flip_comm]; exact adj_symm.mpr (adj_flip _ d.q)
        · intro h
          have h1 : flip e r1 = flip (flip (flip x r1) d.p) d.q := by
            rw [← he_eq]; funext k; simp only [flip]; by_cases k = d.p <;> by_cases k = d.q <;> by_cases k = r1 <;> simp_all
          have h2 : flip x r1 = flip (flip (flip x r1) d.p) d.q := h.trans h1
          have := congrFun h2 d.p
          simp [flip, d.hpq] at this
    obtain ⟨w₁, hw₁S, hadj1, hne1, hv1S, hadjv1, hnev1⟩ := hdet x₁ hx₁ rfl
    obtain ⟨w₂, hw₂S, hadj2, hne2, hv2S, hadjv2, hnev2⟩ := hdet x₂ hx₂ heq.symm
    -- flip e r1 has deg_S ≤ 2 and already has neighbor e ∈ S, so w₁ = w₂!
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      have hsub : ({e, w₁, w₂} : Finset _) ⊆ G.S.filter (Adj (flip e r1)) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨heS, adj_symm.mpr (adj_flip e r1)⟩
        · exact Finset.mem_filter.mpr ⟨hw₁S, hadj1⟩
        · exact Finset.mem_filter.mpr ⟨hw₂S, hadj2⟩
      have hc := Finset.card_le_card hsub
      have h3 : ({e, w₁, w₂} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hne1.symm, hne2.symm]
      have hdeg := G.deg_eq (flip e r1) hr1S
      rw [h3, hdeg] at hc; split at hc <;> omega
    subst hw_eq
    -- w₁ has deg_S ≤ 2 and already has neighbor flip e r1 ∈ S, so flip x₁ r1 = flip x₂ r1!
    have hv_eq : flip x₁ r1 = flip x₂ r1 := by
      by_contra hne
      have hsub : ({flip e r1, flip x₁ r1, flip x₂ r1} : Finset _) ⊆ G.S.filter (Adj w₁) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hr1S, adj_symm.mpr hadj1⟩
        · exact Finset.mem_filter.mpr ⟨hv1S, hadjv1⟩
        · exact Finset.mem_filter.mpr ⟨hv2S, hadjv2⟩
      have hc := Finset.card_le_card hsub
      have h3 : ({flip e r1, flip x₁ r1, flip x₂ r1} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hnev1.symm, hnev2.symm]
      have hdeg := G.deg_eq w₁ hw₁S
      rw [h3, hdeg] at hc; split at hc <;> omega
    exact flip_inj_vert hv_eq
  calc Ec.card = (Ec.image (G.yn2Corner (by omega))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ G.E0.card := Finset.card_le_card himg

/-! ### The endpoint budget -/

/-- `E_c`: vertices of `Y_{n-2}` with `ε₁ = 0`, `r = 1` whose fourth square corner is an endpoint. -/
private noncomputable def ecSet (hn : 2 ≤ n) : Finset (Fin n → Bool) :=
  (G.Ym (n - 2)).filter fun x => G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner hn x ∈ G.E0

/-- `ε₁(x)` if `x ∈ Y_{n-1}`-shell (`s(x) = n - 1`), else `0`. -/
private noncomputable def epsTop (x : Fin n → Bool) : Int :=
  if G.sDeg x = n - 1 then (G.eps1 x : Int) else 0

private noncomputable def nbrEps (x : Fin n → Bool) : Int :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y), G.epsTop (flip x i)

/-- The budget `β(x)`. -/
private noncomputable def beta (U : STable) (hn : 2 ≤ n) (x : Fin n → Bool) : Int :=
  U.D * (G.eps1 x : Int) - U.Dp * G.epsTop x + U.Dp * G.nbrEps x +
    (if x ∈ G.ecSet hn then U.D2 else 0)

/-- An edge into `Y_{n-1}` is bad if its end there is adjacent to an endpoint. -/
private noncomputable def badAt (w : Fin n → Bool) : Bool := decide (G.sDeg w = n - 1 ∧ 0 < G.eps1 w)

private lemma bI_le_epsTop (w : Fin n → Bool) : bI (G.badAt w) ≤ G.epsTop w := by
  unfold bI badAt epsTop
  by_cases h : G.sDeg w = n - 1 ∧ 0 < G.eps1 w
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left h.1]
    have := h.2
    omega
  · rw [ite_eq_right (by simpa using h)]
    split_ifs <;> omega

private lemma eps1_le_sDeg (x : Fin n → Bool) : G.eps1 x ≤ G.sDeg x := by
  unfold eps1 sDeg
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact G.E0_sub hi

/-- `yn2Corner x` is the fourth corner of the square through the two `Y`-neighbours. -/
private lemma yn2Corner_eq_of (hn : 2 ≤ n) {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2))
    {p q : Fin n} (hpq : p ≠ q) (hp : flip x p ∈ G.Y) (hq : flip x q ∈ G.Y) :
    G.yn2Corner hn x = flip (flip x p) q := by
  simp only [yn2Corner, hx, ↓reduceDIte]
  set p' := Classical.choose (G.yn2_exists_pair hn hx)
  set q' := Classical.choose (Classical.choose_spec (G.yn2_exists_pair hn hx))
  have hspec := Classical.choose_spec (Classical.choose_spec (G.yn2_exists_pair hn hx))
  rcases G.yn2_nbrs hn hx hpq hp hq hspec.2.1 with h1 | h1 <;>
    rcases G.yn2_nbrs hn hx hpq hp hq hspec.2.2.1 with h2 | h2
  · exact absurd (h1.trans h2.symm) hspec.1
  · simp only [p', q', h1, h2]
  · simp only [p', q', h1, h2, flip_comm]
  · exact absurd (h1.trans h2.symm) hspec.1

/-- Double counting along `Y–Y` edges. -/
private lemma sum_nbr_eq (F : (Fin n → Bool) → Int) :
    ∑ x ∈ G.Y, ∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y), F (flip x i) =
      ∑ x ∈ G.Y, (G.yDeg x : Int) * F x := by
  have h1 : ∀ x : Fin n → Bool,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y), F (flip x i)) =
      ∑ i : Fin n, if flip x i ∈ G.Y then F (flip x i) else 0 :=
    fun x => Finset.sum_filter _ _
  have h2 : ∀ x : Fin n → Bool, (G.yDeg x : Int) * F x =
      ∑ i : Fin n, if flip x i ∈ G.Y then F x else 0 := by
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_congr rfl fun x _ => h2 x,
    Finset.sum_comm, Finset.sum_comm (s := G.Y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : ∀ f : (Fin n → Bool) → Int,
      (∑ x ∈ G.Y, f x) = ∑ x : Fin n → Bool, if x ∈ G.Y then f x else 0 := by
    intro f
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hu, hu]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun v => flip v i, fun v => flip v i, fun v => flip_self v i, fun v => flip_self v i⟩
  have h4 : ∀ x : Fin n → Bool,
      (if x ∈ G.Y then (if flip x i ∈ G.Y then F (flip x i) else 0) else 0) =
      (if flip x i ∈ G.Y then (if flip (flip x i) i ∈ G.Y then F (flip x i) else 0) else 0) := by
    intro x
    rw [flip_self]
    by_cases hx : x ∈ G.Y <;> by_cases hxi : flip x i ∈ G.Y <;> simp [hx, hxi]
  conv_rhs => rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun x _ => h4 x

/-- The budgets add up to at most `2(n-1) D + 2 D₂`. -/
private theorem sum_beta_le (U : STable) (hsn : G.isSnake = true) (hn : 2 ≤ n)
    (h8 : 8 < G.S.card) (hD2 : 0 ≤ U.D2) :
    ∑ x ∈ G.Y, G.beta U hn x ≤ 2 * ((n - 1 : Nat) : Int) * U.D + 2 * U.D2 := by
  have hsplit : ∑ x ∈ G.Y, G.beta U hn x =
      U.D * ∑ x ∈ G.Y, (G.eps1 x : Int) - U.Dp * ∑ x ∈ G.Y, G.epsTop x +
        U.Dp * ∑ x ∈ G.Y, G.nbrEps x + ∑ x ∈ G.Y, (if x ∈ G.ecSet hn then U.D2 else 0) := by
    unfold beta
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hnbr : ∑ x ∈ G.Y, G.nbrEps x = ∑ x ∈ G.Y, G.epsTop x := by
    unfold nbrEps
    rw [G.sum_nbr_eq G.epsTop]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold epsTop
    split_ifs with h
    · have hsy := G.sDeg_add_yDeg x
      have hy : G.yDeg x = 1 := by omega
      rw [hy]
      simp
    · simp
  have heps := G.sum_eps1_Y hn
  simp only [hsn, ↓reduceIte] at heps
  have heps' : ∑ x ∈ G.Y, (G.eps1 x : Int) = 2 * ((n - 1 : Nat) : Int) := by
    rw [← Nat.cast_sum, heps]
    push_cast
    ring
  have hec : ∑ x ∈ G.Y, (if x ∈ G.ecSet hn then U.D2 else 0) ≤ 2 * U.D2 := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    have hc0 : (G.ecSet hn).card ≤ G.E0.card := G.Ec_card_le_E0 hn h8
    have hE := G.E0_card
    simp only [hsn, ↓reduceIte] at hE
    have hc1 : (G.Y ∩ G.ecSet hn).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
    have hc2 : ((G.Y ∩ G.ecSet hn).card : Int) ≤ 2 := by exact_mod_cast hc1
    nlinarith
  rw [hsplit, hnbr, heps']
  linarith

/-- The facts about the edge `x — flip x i` of a snake. -/
private theorem sedgeOK_of_snake {x : Fin n → Bool} (hx : x ∈ G.Y) {i : Fin n}
    (hi : flip x i ∈ G.Y) :
    sedgeOK n (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i) (G.badAt (flip x i)) = true := by
  have h1 := G.le_phi_add x i
  have h2 := G.phi_add_sDeg_le hi
  have h3 := G.phi_add_sDeg_flip_le hx i
  have hA : G.badAt (flip x i) = true → G.sDeg (flip x i) = n - 1 := by
    intro h
    unfold badAt at h
    exact (of_decide_eq_true h).1
  have hB : G.sDeg (flip x i) = n - 1 → G.badAt (flip x i) = false → G.sDeg x % 2 = 0 := by
    intro ht hb
    have he0 : G.eps1 (flip x i) = 0 := by
      unfold badAt at hb
      have hn := of_decide_eq_false hb
      by_contra hne
      exact hn ⟨ht, Nat.pos_of_ne_zero hne⟩
    have hw : flip x i ∈ G.Ym (n - 1) := Finset.mem_filter.mpr ⟨hi, ht⟩
    have hxx : flip (flip x i) i ∈ G.Y := by rw [flip_self]; exact hx
    have hb := G.yn1_edge_balance hw hxx
    have hev := G.even_twoR (flip x i)
    rw [flip_self, he0] at hb
    omega
  unfold sedgeOK
  exact decide_eq_true ⟨hA, hB, by omega, by omega, by omega⟩

/-- `W(x) + β(x) ≥ 0` for every `x ∈ Y` of a snake with `|S| > 4n`, if the table passes. -/
private theorem charge_nonneg (U : STable) (hsn : G.isSnake = true) (hn : 7 ≤ n)
    (hbig : 4 * n < G.S.card) (hDp : 0 ≤ U.Dp) (hD2 : 0 ≤ U.D2)
    (hlam : ∀ s, s < n - 2 → U.T.lamAt s ≤ U.T.C)
    (h2 : s2all n U = true) (h3 : s3all n U = true) (h4 : s4all n U = true)
    {x : Fin n → Bool} (hx : x ∈ G.Y) :
    0 ≤ G.edgeCharge U.T x + G.beta U (by omega) x := by
  have hn2 : 2 ≤ n := by omega
  have hsy := G.sDeg_add_yDeg x
  have hloc := G.local_identity hx
  have he2 := G.eps1_le_two x
  have hes := G.eps1_le_sDeg x
  have hec0 : 0 ≤ (if x ∈ G.ecSet hn2 then U.D2 else 0) := by split_ifs <;> omega
  rcases (by omega : G.sDeg x + 3 ≤ n ∨ G.sDeg x = n - 2 ∨ G.sDeg x = n - 1 ∨ G.sDeg x = n)
    with hs | hs | hs | hs
  · -- `s ≤ n - 3`
    have hyk : G.yDeg x = n - G.sDeg x := by omega
    have hloc' : G.twoR x + (∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
        (G.sDeg (flip x i) + G.phi x i)) + G.eps1 x + (n - G.sDeg x) =
        2 * G.sDeg x + (n - G.sDeg x) * (n - G.sDeg x) := by
      rw [← hyk]; omega
    have hlocI : (G.twoR x : Int) + (∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
        ((G.sDeg (flip x i) : Int) + (G.phi x i : Int))) + (G.eps1 x : Int) +
        ((n - G.sDeg x : Nat) : Int) =
        2 * (G.sDeg x : Int) + ((n - G.sDeg x : Nat) : Int) * ((n - G.sDeg x : Nat) : Int) := by
      exact_mod_cast hloc'
    have hA := alg_snake (Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y)) (n - G.sDeg x)
      (by rw [← hyk]; rfl) (by omega)
      U.T.A U.T.B U.T.C (U.T.lamAt (G.sDeg x)) (U.T.star n (G.sDeg x)) (G.sDeg x : Int)
      (G.twoR x : Int) (G.eps1 x : Int) U.D U.Dp
      (fun i => U.T.g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i))
      (fun i => bI (G.badAt (flip x i)))
      (fun i => (G.sDeg (flip x i) : Int) + (G.phi x i : Int))
      (hlam _ (by omega)) (Int.natCast_nonneg _) hlocI
      (fun i hi => by
        have hY := (Finset.mem_filter.mp hi).2
        have k1 := G.phi_add_sDeg_flip_le hx i
        have k2 := G.phi_add_sDeg_le hY
        exact s2all_spec h2 _ (by omega) _ (by omega) hes _ (by omega) _ _ (by omega)
          (G.sedgeOK_of_snake hx hY))
    have hnb : ∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
        bI (G.badAt (flip x i)) ≤ G.nbrEps x :=
      Finset.sum_le_sum fun i _ => G.bI_le_epsTop _
    have hnb' := mul_le_mul_of_nonneg_left hnb hDp
    have htop : G.epsTop x = 0 := by unfold epsTop; rw [ite_eq_right (by omega)]
    unfold edgeCharge beta
    rw [htop]
    linarith
  · -- `s = n - 2`
    have hx2 : x ∈ G.Ym (n - 2) := Finset.mem_filter.mpr ⟨hx, hs⟩
    have hc2 : (Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y)).card = 2 := by
      change G.yDeg x = 2; omega
    obtain ⟨p, q, hpq, hNpq⟩ := Finset.card_eq_two.mp hc2
    have hpm : p ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hNpq]; simp
    have hqm : q ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hNpq]; simp
    have hp : flip x p ∈ G.Y := (Finset.mem_filter.mp hpm).2
    have hq : flip x q ∈ G.Y := (Finset.mem_filter.mp hqm).2
    have hφp := G.phi_eq_of_yn2 hn2 hx2 hpq hp hq
    have hφq := G.phi_eq_of_yn2 hn2 hx2 hpq.symm hq hp
    rw [flip_comm x q p] at hφq
    have hφ : G.phi x q = G.phi x p := by rw [hφp, hφq]
    have hφ1 : G.phi x p ≤ 1 := by rw [hφp]; split_ifs <;> omega
    have htR2 : G.eps1 x = 0 → 2 ≤ G.twoR x := fun he =>
      G.yn2_twoR_ge_two (by omega) (by omega) hx2 he
    have hev := G.even_twoR x
    have hEc : G.eps1 x = 0 → G.twoR x = 2 → G.phi x p = 0 → x ∈ G.ecSet hn2 := by
      intro he hr hφ0
      have hc := G.yn2_corner_of_twoR_two hn2 (by omega) hx2 he hr hpq hp hq
      have hcY : flip (flip x p) q ∉ G.Y := by
        intro hY
        rw [hφp, ite_eq_left hY] at hφ0
        exact absurd hφ0 one_ne_zero
      have hcS : flip (flip x p) q ∈ G.S := by
        by_contra h
        exact hcY (G.mem_Y.mpr h)
      have hcE : flip (flip x p) q ∈ G.E0 := by
        by_contra h
        exact hc (Finset.mem_sdiff.mpr ⟨hcS, h⟩)
      unfold ecSet
      refine Finset.mem_filter.mpr ⟨hx2, he, hr, ?_⟩
      rw [G.yn2Corner_eq_of hn2 hx2 hpq hp hq]
      exact hcE
    rw [hNpq, Finset.sum_pair hpq, hφ] at hloc
    have hep := G.sedgeOK_of_snake hx hp
    have heq := G.sedgeOK_of_snake hx hq
    rw [hs] at hep heq
    rw [hφ] at heq
    have k1 := G.phi_add_sDeg_flip_le hx p
    have k2 := G.phi_add_sDeg_flip_le hx q
    have hcy : G.yDeg x = 2 := by omega
    rw [hcy] at hloc
    have hpre : s3pre n (G.sDeg (flip x p)) (G.sDeg (flip x q)) (G.phi x p) (G.eps1 x)
        (G.badAt (flip x p)) (G.badAt (flip x q)) = true := by
      unfold s3pre
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨decide_eq_true ⟨by omega, by omega, fun h => by have := htR2 h; omega⟩, hep⟩, heq⟩
    have hc := s3all_spec h3 _ (by omega) _ (by omega) _ (by omega) _ (by omega) _ _ hpre
    have htr : 2 * (n - 2) + 2 - (G.sDeg (flip x p) + G.sDeg (flip x q) + 2 * G.phi x p +
        G.eps1 x) = G.twoR x := by omega
    unfold s3val at hc
    rw [htr] at hc
    have hecb : (if G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.phi x p = 0 then U.D2 else 0) ≤
        (if x ∈ G.ecSet hn2 then U.D2 else 0) := by
      by_cases h1 : G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.phi x p = 0
      · rw [ite_eq_left h1, ite_eq_left (hEc h1.1 h1.2.1 h1.2.2)]
      · rw [ite_eq_right h1]
        exact hec0
    have hnb : G.nbrEps x = G.epsTop (flip x p) + G.epsTop (flip x q) := by
      unfold nbrEps
      rw [hNpq, Finset.sum_pair hpq]
    have hb1 := G.bI_le_epsTop (flip x p)
    have hb2 := G.bI_le_epsTop (flip x q)
    have hm := mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hDp
    have htop : G.epsTop x = 0 := by unfold epsTop; rw [ite_eq_right (by omega)]
    unfold edgeCharge beta
    rw [hNpq, Finset.sum_pair hpq, hs, hφ, htop, hnb]
    linarith
  · -- `s = n - 1`
    have hx1 : x ∈ G.Ym (n - 1) := Finset.mem_filter.mpr ⟨hx, hs⟩
    have hc1 : (Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y)).card = 1 := by
      change G.yDeg x = 1; omega
    obtain ⟨p, hNp⟩ := Finset.card_eq_one.mp hc1
    have hpm : p ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hNp]; simp
    have hp : flip x p ∈ G.Y := (Finset.mem_filter.mp hpm).2
    have hφ0 : G.phi x p = 0 := by have := G.phi_add_sDeg_le hp; omega
    have hb := G.yn1_edge_balance hx1 hp
    have hev := G.even_twoR x
    have hep := G.sedgeOK_of_snake hx hp
    rw [hs, hφ0] at hep
    have k1 := G.phi_add_sDeg_flip_le hx p
    have hfull : ¬(G.sDeg (flip x p) = n - 1 ∧ G.eps1 x = 0 ∧ G.badAt (flip x p) = false) := by
      rintro ⟨ht, he0, hbad⟩
      have hw0 : G.eps1 (flip x p) = 0 := by
        unfold badAt at hbad
        have hn' := of_decide_eq_false hbad
        by_contra hne
        exact hn' ⟨ht, Nat.pos_of_ne_zero hne⟩
      exact G.yn1_nbr_ne_full hx1 hp he0 hw0 (by omega) ht
    have hpre : s4pre n (G.sDeg (flip x p)) (G.eps1 x) (G.badAt (flip x p)) = true := by
      unfold s4pre
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true ⟨by omega, by omega, hfull⟩, hep⟩
    have hc := s4all_spec h4 _ (by omega) _ (by omega) _ hpre
    have htr : 2 * (n - 1) - (G.sDeg (flip x p) + G.eps1 x) = G.twoR x := by omega
    unfold s4val at hc
    rw [htr] at hc
    have hnb : G.nbrEps x = G.epsTop (flip x p) := by
      unfold nbrEps
      rw [hNp, Finset.sum_singleton]
    have hb1 := G.bI_le_epsTop (flip x p)
    have hm := mul_le_mul_of_nonneg_left hb1 hDp
    have htop : G.epsTop x = (G.eps1 x : Int) := by unfold epsTop; rw [ite_eq_left hs]
    unfold edgeCharge beta
    rw [hNp, Finset.sum_singleton, hs, hφ0, htop, hnb]
    linarith
  · -- `s = n` is impossible
    exfalso
    have hyn := G.yn_eq_zero (by omega)
      (by simp only [hsn, ↓reduceIte]; omega)
    have hxn : x ∈ G.Ym n := Finset.mem_filter.mpr ⟨hx, hs⟩
    unfold ym at hyn
    rw [Finset.card_eq_zero] at hyn
    rw [hyn] at hxn
    exact Finset.notMem_empty _ hxn

/-- The sum of the charges over `Y` (snakes). -/
private theorem sum_edgeCharge_snake (T : Table) (hsn : G.isSnake = true) (hn : 7 ≤ n)
    (h4 : 4 < G.S.card) :
    ∑ x ∈ G.Y, G.edgeCharge T x =
      T.A * ((2 ^ n : Nat) : Int) - T.A * (G.S.card : Int) +
      T.B * ((n - 2 : Nat) : Int) * (G.S.card : Int) + 2 * T.B +
      2 * T.C * (G.S.card : Int) - 4 * T.C -
      T.E * ((∑ k ∈ Finset.range (mStar n + 1), k * G.ym k : Nat) : Int) := by
  have hsplit : ∑ x ∈ G.Y, G.edgeCharge T x =
      T.A * (G.Y.card : Int) + T.B * ((∑ x ∈ G.Y, G.sDeg x : Nat) : Int) +
      T.C * ((∑ x ∈ G.Y, G.twoR x : Nat) : Int) +
      (∑ x ∈ G.Y, ∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
        T.g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i)) -
      T.E * ((∑ x ∈ G.Y, (if G.sDeg x ≤ mStar n then G.sDeg x else 0) : Nat) : Int) := by
    unfold edgeCharge Table.star
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_sum, ← Finset.mul_sum]
    ring
  have hY : G.Y.card + G.S.card = 2 ^ n := by
    have := G.shell_sum
    rw [G.sum_ym_eq_card_Y] at this
    omega
  have hsd : ∑ x ∈ G.Y, G.sDeg x = (n - 2) * G.S.card + 2 := by
    have h : ∑ x ∈ G.Y, G.sDeg x = ∑ m ∈ Finset.range (n + 1), m * G.ym m :=
      G.sum_f_over_Y (fun m => m)
    rw [h, G.shell_deg1 (by omega)]
    simp [hsn]
  have htr : ∑ x ∈ G.Y, G.twoR x + 4 = 2 * G.S.card := by
    have := G.sum_twoR_Y h4
    simp only [hsn, ↓reduceIte] at this
    omega
  have hM : mStar n + 1 ≤ n + 1 := by unfold mStar; omega
  have hst : ∑ x ∈ G.Y, (if G.sDeg x ≤ mStar n then G.sDeg x else 0) =
      ∑ k ∈ Finset.range (mStar n + 1), k * G.ym k := by
    have h : ∑ x ∈ G.Y, (if G.sDeg x ≤ mStar n then G.sDeg x else 0) =
        ∑ m ∈ Finset.range (n + 1), (if m ≤ mStar n then m else 0) * G.ym m :=
      G.sum_f_over_Y (fun m => if m ≤ mStar n then m else 0)
    rw [h, ← Finset.sum_range_add_sum_Ico _ hM]
    rw [Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_left (by omega)]
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [ite_eq_right (by omega), zero_mul]
  have hYI : (G.Y.card : Int) = ((2 ^ n : Nat) : Int) - (G.S.card : Int) := by
    rw [← hY]; push_cast; ring
  have htrI : ((∑ x ∈ G.Y, G.twoR x : Nat) : Int) = 2 * (G.S.card : Int) - 4 := by
    have : ((∑ x ∈ G.Y, G.twoR x : Nat) : Int) + 4 = 2 * (G.S.card : Int) := by
      exact_mod_cast htr
    linarith
  rw [hsplit, G.sum_edge_antisymm T.g (fun a b p => T.g_antisymm a b p), hsd, htrI, hst, hYI]
  push_cast
  ring

/-- Summing the charges: `K V ≤ N`. -/
private theorem K_mul_le (U : STable) (hsn : G.isSnake = true) (hn : 7 ≤ n)
    (hbig : 4 * n < G.S.card) (hE : 0 ≤ U.T.E) (hDp : 0 ≤ U.Dp) (hD2 : 0 ≤ U.D2)
    (hlam : ∀ s, s < n - 2 → U.T.lamAt s ≤ U.T.C)
    (h2 : s2all n U = true) (h3 : s3all n U = true) (h4 : s4all n U = true)
    (hstar : G.S.card ≤ 8 * ∑ k ∈ Finset.range (mStar n + 1), k * G.ym k + 7) :
    U.T.K n * (G.S.card : Int) ≤ U.N n := by
  have hpos : 0 ≤ ∑ x ∈ G.Y, (G.edgeCharge U.T x + G.beta U (by omega) x) :=
    Finset.sum_nonneg fun x hx =>
      G.charge_nonneg U hsn hn hbig hDp hD2 hlam h2 h3 h4 hx
  rw [Finset.sum_add_distrib, G.sum_edgeCharge_snake U.T hsn hn (by omega)] at hpos
  have hb := G.sum_beta_le U hsn (by omega) (by omega) hD2
  have hstarI : (G.S.card : Int) ≤
      8 * ((∑ k ∈ Finset.range (mStar n + 1), k * G.ym k : Nat) : Int) + 7 := by
    exact_mod_cast hstar
  have hEm := mul_le_mul_of_nonneg_left hstarI hE
  unfold Table.K STable.N
  linarith

end CubeSubgraph

end LeapsInBounds.Proofs.HypercubeShell

namespace LeapsInBounds.Proofs.SnakeEdgeLP

open LeapsInBounds.SnakeInTheBox LeapsInBounds.Proofs.HypercubeShell
  LeapsInBounds.Proofs.CoilEdgeLP

/-- The general theorem: a table that passes `snakeCheck n v` proves `s(n) ≤ v`. -/
public theorem snakeUpperBound_of_check (n v : Nat) (U : STable) (h : snakeCheck n v U = true) :
    UpperBound n v := by
  obtain ⟨hb, hl, h2, h3, h4⟩ := snakeCheck_spec h
  obtain ⟨hn, hv4, hE, hDp, hD2, hK, hKv⟩ := sbasicOK_spec hb
  intro m p hp
  by_cases hbig : 4 * n < m + 1
  swap; · omega
  have hL : 1 ≤ m := by omega
  have hcard := CubeSubgraph.ofSnake_card hp hL
  have hsn := CubeSubgraph.ofSnake_isSnake hp hL
  have hstar := zemor_c5_star_snake hp hn hL
  have hKV := (CubeSubgraph.ofSnake hp hL).K_mul_le U hsn hn (by rw [hcard]; omega) hE hDp hD2
    (lamOK_spec hl) h2 h3 h4 (by rw [hcard]; exact hstar)
  rw [hcard] at hKV
  have hlt : U.T.K n * ((m + 1 : Nat) : Int) < U.T.K n * ((v + 2 : Nat) : Int) :=
    lt_of_le_of_lt hKV hKv
  have hm := lt_of_mul_lt_mul_left hlt hK.le
  push_cast at hm
  omega

/-! ### The weight tables (integer roundings of LP dual solutions) -/

/-- Weight table for `s(10) ≤ 488`. -/
@[expose] public def stable10 : STable where
  T := {
    A := 3573, B := -510, C := 79, E := 0,
    lam := [77, 76, 76, 5, 19, -115, -76, -76],
    bd := [(0, 5, 0, -7), (0, 6, 0, -34), (0, 7, 0, -178), (1, 5, 0, -9),
      (1, 6, 0, -50), (1, 7, -433, 76), (1, 8, -120, 0), (2, 5, 0, -13),
      (2, 6, -101, 0), (2, 7, -357, 76), (2, 8, 0, -41), (3, 5, -27, 0),
      (3, 6, -101, 0), (3, 7, -281, 0), (3, 8, -277, 0), (4, 5, -27, 0),
      (4, 6, -25, 0), (4, 7, -204, 0), (4, 8, -198, 0), (5, 7, -128, 0),
      (5, 8, -434, 0), (6, 7, -52, 0), (6, 8, -279, -76), (6, 9, -79, 0),
      (7, 8, -101, -76), (8, 9, -236, 0)] }
  D := 749
  Dp := 0
  D2 := 490

public theorem snake_10_upper : UpperBound 10 488 :=
  snakeUpperBound_of_check 10 488 stable10 (by decide +kernel)

/-- Weight table for `s(11) ≤ 979`. -/
@[expose] public def stable11 : STable where
  T := {
    A := 4783, B := -597, C := 81, E := 32,
    lam := [81, 60, 80, 0, 0, 0, 0, -96, -80],
    bd := [(0, 7, 0, -81), (0, 8, 0, -214), (1, 7, 0, -121), (1, 8, -487, 60),
      (2, 7, -242, 0), (2, 8, -427, 80), (3, 7, -242, 0), (3, 8, -347, 0),
      (3, 9, 0, -106), (4, 7, -146, 0), (4, 8, -267, 0), (5, 7, -50, 0),
      (5, 8, -186, 0), (5, 9, -106, -163), (6, 8, -106, 0), (6, 9, -53, 0),
      (6, 10, -53, 0), (7, 8, -26, 0), (7, 9, -335, -96), (8, 9, -135, -80),
      (8, 10, -215, 0), (9, 10, -108, 0)] }
  D := 648
  Dp := 378
  D2 := 431

public theorem snake_11_upper : UpperBound 11 979 :=
  snakeUpperBound_of_check 11 979 stable11 (by decide +kernel)

/-- Weight table for `s(12) ≤ 1966`. -/
@[expose] public def stable12 : STable where
  T := {
    A := 26993, B := -2994, C := 367, E := 260,
    lam := [357, 183, 357, 39, 0, -302, -62, -687, -497, -367],
    bd := [(0, 7, 0, -271), (0, 8, 0, -583), (0, 9, 0, -1095), (1, 7, 0, -361),
      (1, 8, -1234, -258), (1, 9, -2373, 183), (1, 10, -839, 0), (2, 7, -691, -196),
      (2, 8, -1886, 137), (2, 9, -2190, 357), (2, 10, -23, 0), (3, 7, -1084, 0),
      (3, 8, -1750, 0), (3, 9, -1823, 0), (3, 10, -1573, 0), (4, 7, -1084, 0),
      (4, 8, -1253, 0), (4, 9, -1456, 0), (4, 10, -23, -734), (5, 7, -396, 0),
      (5, 8, -756, 0), (5, 9, -1089, 0), (5, 10, -2307, 0), (6, 8, -259, 0),
      (6, 9, -722, 0), (6, 10, -757, -734), (6, 11, -81, 0), (7, 9, -355, 0),
      (7, 10, -3041, 0), (8, 10, -1728, -497), (8, 11, -815, 0), (9, 10, -746, -367),
      (10, 11, -1549, 0)] }
  D := 4509
  Dp := 0
  D2 := 3029

public theorem snake_12_upper : UpperBound 12 1966 :=
  snakeUpperBound_of_check 12 1966 stable12 (by decide +kernel)

/-- Weight table for `s(13) ≤ 3943`. -/
@[expose] public def stable13 : STable where
  T := {
    A := 203015, B := -20283, C := 2334, E := 1876,
    lam := [2327, 1148, 2298, 0, 0, 0, 0, -598, 0, -3232, -2298],
    bd := [(0, 9, 0, -4551), (0, 10, 0, -7631), (1, 9, -12727, -462), (1, 10, -16410, 1148),
      (2, 9, -15145, 1493), (2, 10, -15262, 2298), (3, 9, -13652, 0), (3, 10, -12964, 0),
      (3, 11, -1438, 0), (4, 9, -10420, 0), (4, 10, -10666, 0), (5, 9, -7187, 0),
      (5, 10, -8368, 0), (5, 11, -6105, 0), (6, 9, -3955, 0), (6, 10, -6069, 0),
      (7, 9, -723, 0), (7, 10, -3771, 0), (7, 11, -10174, -598), (8, 10, -1473, 0),
      (8, 11, -3052, 0), (8, 12, -3052, 0), (9, 11, -10772, -4667), (10, 11, -5421, -2298),
      (10, 12, -7720, 0), (11, 12, -3860, 0)] }
  D := 20914
  Dp := 12387
  D2 := 15439

public theorem snake_13_upper : UpperBound 13 3943 :=
  snakeUpperBound_of_check 13 3943 stable13 (by decide +kernel)

/-- Weight table for `s(14) ≤ 7907`. -/
@[expose] public def stable14 : STable where
  T := {
    A := 152616, B := -13853, C := 1445, E := 2164,
    lam := [1428, 109, 1428, 0, 545, -440, 0, -1609, -708, -3050, -1445, -1445],
    bd := [(0, 9, 0, -2322), (0, 10, 0, -1236), (0, 11, 0, -5262), (1, 9, -5917, -1124),
      (1, 10, 0, -1853), (1, 11, -10632, 109), (1, 12, -3549, 0), (2, 9, -10912, 811),
      (2, 10, -3707, 0), (2, 11, -10523, 1428), (3, 9, -9290, 0), (3, 10, -3707, 0),
      (3, 11, -9078, 0), (3, 12, -6439, 0), (4, 9, -9290, 545), (4, 10, -2262, 0),
      (4, 11, -7633, 263), (4, 12, 0, -2073), (5, 9, -6240, 0), (5, 10, -817, 0),
      (5, 11, -6188, 0), (5, 12, -9329, 0), (6, 9, -3190, 0), (6, 11, -4743, 0),
      (6, 12, -4963, 0), (7, 9, -140, 0), (7, 11, -3298, 0), (7, 12, -12219, 0),
      (8, 11, -1853, 0), (8, 12, -4963, -2890), (8, 13, -1476, 0), (9, 11, -408, 0),
      (9, 12, -15109, 0), (10, 12, -9298, -1445), (10, 13, -4366, 0), (11, 12, -3926, -1445),
      (12, 13, -7256, 0)] }
  D := 20889
  Dp := 0
  D2 := 14072

public theorem snake_14_upper : UpperBound 14 7907 :=
  snakeUpperBound_of_check 14 7907 stable14 (by decide +kernel)

/-- Weight table for `s(15) ≤ 15846`. -/
@[expose] public def stable15 : STable where
  T := {
    A := 483606, B := -40219, C := 3990, E := 12181,
    lam := [3977, -1788, 3830, 285, 201, 0, 0, -137, 0, -3550, -4041, -3815, -3830],
    bd := [(0, 9, 0, -1731), (0, 10, 0, -6062), (0, 11, 0, -3562), (0, 12, 0, -15158),
      (1, 9, 0, -2163), (1, 10, 0, -8083), (1, 11, 0, -5344), (1, 12, -30316, 0),
      (2, 9, 0, -2884), (2, 10, -25841, 796), (2, 11, -10687, 0), (2, 12, -30316, 3830),
      (3, 9, 0, -4326), (3, 10, -24249, 0), (3, 11, -10687, 0), (3, 12, -26487, 0),
      (4, 9, -8653, 0), (4, 10, -24249, 0), (4, 11, -6872, 0), (4, 12, -22657, 0),
      (5, 9, -8653, 0), (5, 10, -20207, 0), (5, 11, -3057, 0), (5, 12, -18827, 0),
      (5, 13, -7339, 0), (6, 9, -5102, 0), (6, 10, -16166, 0), (6, 12, -14998, 0),
      (7, 9, -1552, 0), (7, 10, -12124, 0), (7, 12, -11168, 0), (7, 13, -7339, -7980),
      (8, 10, -8083, 0), (8, 12, -7339, 0), (9, 10, -4041, 0), (9, 12, -3509, 0),
      (9, 13, -19748, -3550), (10, 13, -7659, 0), (10, 14, -7659, 0), (11, 13, -23298, -7980),
      (12, 13, -11809, -3830), (12, 14, -15639, 0), (13, 14, -7819, 0)] }
  D := 39418
  Dp := 23619
  D2 := 31278

public theorem snake_15_upper : UpperBound 15 15846 :=
  snakeUpperBound_of_check 15 15846 stable15 (by decide +kernel)

end LeapsInBounds.Proofs.SnakeEdgeLP
