module

public import LeapsInBounds.Statements.SnakeInTheBox
public import LeapsInBounds.Proofs.HypercubeEdgeShell
public import LeapsInBounds.Proofs.HypercubeStarCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coils: the shell LP with edges between shells

For a coil `S ⊆ Q_n` with complement `Y`, give every `x ∈ Y` the integer charge
`W(x) = A + B s(x) + C 2r(x) + ∑_{i : flip x i ∈ Y} g(s(x), s(flip x i), φ(x, i)) - E s(x) [s(x) ≤ M*]`
where `s` is the number of `S`-neighbours, `2r` is `twoR`, `φ` is the edge statistic of
`HypercubeEdgeShell`, `M* = mStar n` and `g` is antisymmetric in its first two arguments.
Summing over `Y`, the `g`-terms cancel (`sum_edge_antisymm`), and the shell identities
(`shell_sum`, `shell_deg1`, `sum_twoR_Y`) with the star cut `zemor_c5_star_coil` give
`K |S| ≤ 8 A 2^n` with `K = 8A - 8B(n-2) - 16C + E`, provided `W(x) ≥ 0` for every `x`.

`W(x) ≥ 0` is reduced to a finite check of the weight table (`check`), proved by
`decide +kernel`:
- `s ≤ n-3`: by the local identity, `W(x) ≥ ∑_i (g_i - λ_s(t_i + φ_i)) + a_0(s)` when
  `λ_s ≤ C`; each of the `n - s` edge terms is checked separately (`c2all`);
- `s = n-2`: both `Y`-edges have the same `φ ∈ {0, 1}`, `2r = 2(n-2) + 2 - t_1 - t_2 - 2φ ≥ 2`,
  and `2r = 2` forces `φ = 1` (`c3all`);
- `s = n-1`: `φ = 0`, `2r = 2(n-1) - t` with `t` even and `t ≠ n-1` (`c4all`);
- `s = n` does not occur.
Every edge also satisfies `edgeOK` (`edgeOK_of_coil`).

The weight tables are integer roundings of dual solutions of the LP over shell sizes and
the numbers of edges between shells (found and proved by GitHub Copilot CLI for weiwenlan).
The shell LP is from Hashimoto 2026 and Byrnes, Harley and Spinu 2026, the star cut from
Zémor and Hashimoto, and the Lean framework (`HypercubeShell`, `HypercubeF1Cuts`,
`HypercubeStarCut`) from pinetail-a.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CoilEdgeLP

/-! ### Weight tables and the finite check (computable, checked by the kernel) -/

/-- A weight table. `bd` lists `(a, b, β, δ)` with `a < b`, meaning `g(a, b, φ) = β + δ φ`. -/
structure Table where
  A : Int
  B : Int
  C : Int
  E : Int
  lam : List Int
  bd : List (Nat × Nat × Int × Int)

namespace Table

/-- The edge weight for `a < b` (zero if the pair is not listed). -/
def f (T : Table) (a b p : Nat) : Int :=
  match T.bd.find? (fun e => e.1 == a && e.2.1 == b) with
  | some e => e.2.2.1 + e.2.2.2 * (p : Int)
  | none => 0

/-- The antisymmetric edge weight. -/
def g (T : Table) (a b p : Nat) : Int :=
  if a < b then T.f a b p else if b < a then -T.f b a p else 0

theorem g_antisymm (T : Table) (a b p : Nat) : T.g b a p = -T.g a b p := by
  unfold g
  by_cases h1 : a < b <;> by_cases h2 : b < a <;> simp only [h1, h2, if_true, if_false] <;> omega

def lamAt (T : Table) (s : Nat) : Int := T.lam.getD s 0

/-- The star-cut term `E s [s ≤ M*]`. -/
def star (T : Table) (n s : Nat) : Int :=
  T.E * ((if s ≤ HypercubeShell.mStar n then s else 0 : Nat) : Int)

def K (T : Table) (n : Nat) : Int := 8 * T.A - 8 * T.B * ((n - 2 : Nat) : Int) - 16 * T.C + T.E

end Table

/-- The facts about one `Y–Y` edge `x — flip x i` of a long coil, with `s = s(x)`,
`t = s(flip x i)`, `p = φ(x, i)`. -/
def edgeOK (n s t p : Nat) : Bool :=
  decide ((t = n - 1 → s % 2 = 0 ∧ s ≠ n - 1) ∧ (s = n - 1 → t % 2 = 0 ∧ t ≠ n - 1) ∧
    n ≤ p + s + t + 1 ∧ p + s + 1 ≤ n ∧ p + t + 1 ≤ n)

def c2val (n : Nat) (T : Table) (s t p : Nat) : Int :=
  ((n - s : Nat) : Int) * (T.g s t p - T.lamAt s * ((t : Int) + (p : Int))) +
    (T.A + T.B * (s : Int) +
      T.lamAt s * (2 * (s : Int) + ((n - s : Nat) : Int) * (((n - s : Nat) : Int) - 1)) -
      T.star n s)

def c3pre (n t1 t2 p : Nat) : Bool :=
  decide (t1 + t2 + 2 * p + 2 ≤ 2 * (n - 2) + 2 ∧ (2 * (n - 2) + 2 - (t1 + t2 + 2 * p)) % 2 = 0 ∧
    (2 * (n - 2) + 2 - (t1 + t2 + 2 * p) = 2 → p = 1)) &&
    edgeOK n (n - 2) t1 p && edgeOK n (n - 2) t2 p

def c3val (n : Nat) (T : Table) (t1 t2 p : Nat) : Int :=
  T.A + T.B * ((n - 2 : Nat) : Int) + T.C * ((2 * (n - 2) + 2 - (t1 + t2 + 2 * p) : Nat) : Int) +
    T.g (n - 2) t1 p + T.g (n - 2) t2 p - T.star n (n - 2)

def c4val (n : Nat) (T : Table) (t : Nat) : Int :=
  T.A + T.B * ((n - 1 : Nat) : Int) + T.C * ((2 * (n - 1) - t : Nat) : Int) + T.g (n - 1) t 0 -
    T.star n (n - 1)

def basicOK (n v : Nat) (T : Table) : Bool :=
  decide (7 ≤ n ∧ 4 * n ≤ v ∧ v % 2 = 0 ∧ 0 ≤ T.E ∧ 0 < T.K n ∧
    8 * T.A * ((2 ^ n : Nat) : Int) < T.K n * ((v + 2 : Nat) : Int))

def lamOK (n : Nat) (T : Table) : Bool :=
  (List.range (n - 2)).all fun s => decide (T.lamAt s ≤ T.C)

def c2all (n : Nat) (T : Table) : Bool :=
  (List.range (n - 2)).all fun s => (List.range n).all fun t => (List.range (n + 1)).all fun p =>
    !edgeOK n s t p || decide (0 ≤ c2val n T s t p)

def c3all (n : Nat) (T : Table) : Bool :=
  (List.range n).all fun t1 => (List.range n).all fun t2 => (List.range 2).all fun p =>
    !c3pre n t1 t2 p || decide (0 ≤ c3val n T t1 t2 p)

def c4all (n : Nat) (T : Table) : Bool :=
  (List.range n).all fun t => !edgeOK n (n - 1) t 0 || decide (0 ≤ c4val n T t)

/-- The whole finite check for `c(n) ≤ v`. -/
def check (n v : Nat) (T : Table) : Bool :=
  basicOK n v T && lamOK n T && c2all n T && c3all n T && c4all n T

theorem basicOK_spec {n v : Nat} {T : Table} (h : basicOK n v T = true) :
    7 ≤ n ∧ 4 * n ≤ v ∧ v % 2 = 0 ∧ 0 ≤ T.E ∧ 0 < T.K n ∧
      8 * T.A * ((2 ^ n : Nat) : Int) < T.K n * ((v + 2 : Nat) : Int) :=
  of_decide_eq_true h

theorem lamOK_spec {n : Nat} {T : Table} (h : lamOK n T = true) (s : Nat) (hs : s < n - 2) :
    T.lamAt s ≤ T.C :=
  of_decide_eq_true (List.all_eq_true.mp h s (List.mem_range.mpr hs))

theorem c2all_spec {n : Nat} {T : Table} (h : c2all n T = true) (s : Nat) (hs : s < n - 2)
    (t : Nat) (ht : t < n) (p : Nat) (hp : p < n + 1) (he : edgeOK n s t p = true) :
    0 ≤ c2val n T s t p := by
  have h1 := List.all_eq_true.mp h s (List.mem_range.mpr hs)
  have h2 := List.all_eq_true.mp h1 t (List.mem_range.mpr ht)
  have h3 := List.all_eq_true.mp h2 p (List.mem_range.mpr hp)
  simpa [he] using h3

theorem c3all_spec {n : Nat} {T : Table} (h : c3all n T = true) (t1 : Nat) (h1 : t1 < n)
    (t2 : Nat) (h2 : t2 < n) (p : Nat) (hp : p < 2) (he : c3pre n t1 t2 p = true) :
    0 ≤ c3val n T t1 t2 p := by
  have k1 := List.all_eq_true.mp h t1 (List.mem_range.mpr h1)
  have k2 := List.all_eq_true.mp k1 t2 (List.mem_range.mpr h2)
  have k3 := List.all_eq_true.mp k2 p (List.mem_range.mpr hp)
  simpa [he] using k3

theorem c4all_spec {n : Nat} {T : Table} (h : c4all n T = true) (t : Nat) (ht : t < n)
    (he : edgeOK n (n - 1) t 0 = true) : 0 ≤ c4val n T t := by
  have k1 := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simpa [he] using k1

theorem check_spec {n v : Nat} {T : Table} (h : check n v T = true) :
    basicOK n v T = true ∧ lamOK n T = true ∧ c2all n T = true ∧ c3all n T = true ∧
      c4all n T = true := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hb, hl⟩, h2⟩, h3⟩, h4⟩ := h
  exact ⟨hb, hl, h2, h3, h4⟩

/-- Averaging over the `k` edges at a vertex with `s ≤ n - 3`. -/
theorem alg_many {ι : Type*} (N : Finset ι) (k : Nat) (hk : N.card = k) (hkpos : 0 < k)
    (A B C lam st S tR : Int) (gg tp : ι → Int) (hC : lam ≤ C) (htR : 0 ≤ tR)
    (hloc : tR + ∑ i ∈ N, tp i + (k : Int) = 2 * S + (k : Int) * (k : Int))
    (hterm : ∀ i ∈ N, 0 ≤ (k : Int) * (gg i - lam * tp i) +
      (A + B * S + lam * (2 * S + (k : Int) * ((k : Int) - 1)) - st)) :
    0 ≤ A + B * S + C * tR + ∑ i ∈ N, gg i - st := by
  have hs := Finset.sum_nonneg hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, hk, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have hkI : (0 : Int) < k := by exact_mod_cast hkpos
  have h3 : 0 ≤ (k : Int) * ((C - lam) * tR) :=
    mul_nonneg hkI.le (mul_nonneg (by linarith) htR)
  have hz : tR + ∑ i ∈ N, tp i + (k : Int) - 2 * S - (k : Int) * (k : Int) = 0 := by linarith
  have heq : (k : Int) * (A + B * S + C * tR + ∑ i ∈ N, gg i - st) =
      ((k : Int) * (∑ i ∈ N, gg i - lam * ∑ i ∈ N, tp i) +
        (k : Int) * (A + B * S + lam * (2 * S + (k : Int) * ((k : Int) - 1)) - st)) +
      (k : Int) * ((C - lam) * tR) +
      ((k : Int) * lam) * (tR + ∑ i ∈ N, tp i + (k : Int) - 2 * S - (k : Int) * (k : Int)) := by
    ring
  rw [hz, mul_zero, add_zero] at heq
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_pos_of_neg hkI hneg
  linarith

end LeapsInBounds.Proofs.CoilEdgeLP

/-! ### The charge and its sum -/

namespace LeapsInBounds.Proofs.HypercubeShell

open SnakeInTheBox Finset LeapsInBounds.Proofs.CoilEdgeLP
open scoped Classical

namespace CubeSubgraph

variable {n : Nat} (G : CubeSubgraph n)

/-- The charge `W(x)` of a vertex `x` (meaningful for `x ∈ Y`). -/
noncomputable def edgeCharge (T : Table) (x : Fin n → Bool) : Int :=
  T.A + T.B * (G.sDeg x : Int) + T.C * (G.twoR x : Int) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
      T.g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i) -
    T.star n (G.sDeg x)

/-- Every `Y–Y` edge of a coil with `|S| > 4n` satisfies `edgeOK`. -/
theorem edgeOK_of_coil (hcoil : G.isSnake = false) (hbig : 4 * n < G.S.card)
    {x : Fin n → Bool} (hx : x ∈ G.Y) {i : Fin n} (hi : flip x i ∈ G.Y) :
    edgeOK n (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i) = true := by
  have he : ∀ y, G.eps1 y = 0 := G.eps1_eq_zero_of_coil hcoil
  have h1 := G.le_phi_add x i
  have h2 := G.phi_add_sDeg_le hi
  have h3 := G.phi_add_sDeg_flip_le hx i
  have hA : G.sDeg (flip x i) = n - 1 → G.sDeg x % 2 = 0 ∧ G.sDeg x ≠ n - 1 := by
    intro ht
    have hw : flip x i ∈ G.Ym (n - 1) := Finset.mem_filter.mpr ⟨hi, ht⟩
    have hxx : flip (flip x i) i ∈ G.Y := by rw [flip_self]; exact hx
    have hb := G.yn1_edge_balance hw hxx
    have hne := G.yn1_nbr_ne_full hw hxx (he _) (he _) (by omega)
    have hev := G.even_twoR (flip x i)
    rw [flip_self] at hb hne
    rw [he] at hb
    omega
  have hB : G.sDeg x = n - 1 → G.sDeg (flip x i) % 2 = 0 ∧ G.sDeg (flip x i) ≠ n - 1 := by
    intro hs
    have hw : x ∈ G.Ym (n - 1) := Finset.mem_filter.mpr ⟨hx, hs⟩
    have hb := G.yn1_edge_balance hw hi
    have hne := G.yn1_nbr_ne_full hw hi (he _) (he _) (by omega)
    have hev := G.even_twoR x
    rw [he] at hb
    omega
  unfold edgeOK
  exact decide_eq_true ⟨hA, hB, by omega, by omega, by omega⟩

/-- `W(x) ≥ 0` for every `x ∈ Y` of a coil with `|S| > 4n`, if the table passes the check. -/
theorem edgeCharge_nonneg (T : Table) (hcoil : G.isSnake = false) (hn : 7 ≤ n)
    (hbig : 4 * n < G.S.card) (hlam : ∀ s, s < n - 2 → T.lamAt s ≤ T.C)
    (h2 : c2all n T = true) (h3 : c3all n T = true) (h4 : c4all n T = true)
    {x : Fin n → Bool} (hx : x ∈ G.Y) : 0 ≤ G.edgeCharge T x := by
  have he : ∀ y, G.eps1 y = 0 := G.eps1_eq_zero_of_coil hcoil
  have hsy := G.sDeg_add_yDeg x
  have hloc := G.local_identity hx
  rw [he] at hloc
  have hedge : ∀ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
      edgeOK n (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i) = true := fun i hi =>
    G.edgeOK_of_coil hcoil hbig hx (Finset.mem_filter.mp hi).2
  rcases (by omega : G.sDeg x + 3 ≤ n ∨ G.sDeg x = n - 2 ∨ G.sDeg x = n - 1 ∨ G.sDeg x = n)
    with hs | hs | hs | hs
  · -- `s ≤ n - 3`
    have hyk : G.yDeg x = n - G.sDeg x := by omega
    have hloc' : G.twoR x + (∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
        (G.sDeg (flip x i) + G.phi x i)) + (n - G.sDeg x) =
        2 * G.sDeg x + (n - G.sDeg x) * (n - G.sDeg x) := by
      rw [← hyk]; omega
    have hlocI : (G.twoR x : Int) + (∑ i ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y),
        ((G.sDeg (flip x i) : Int) + (G.phi x i : Int))) + ((n - G.sDeg x : Nat) : Int) =
        2 * (G.sDeg x : Int) + ((n - G.sDeg x : Nat) : Int) * ((n - G.sDeg x : Nat) : Int) := by
      exact_mod_cast hloc'
    exact alg_many (Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y)) (n - G.sDeg x)
      (by rw [← hyk]; rfl) (by omega)
      T.A T.B T.C (T.lamAt (G.sDeg x)) (T.star n (G.sDeg x)) (G.sDeg x : Int) (G.twoR x : Int)
      (fun i => T.g (G.sDeg x) (G.sDeg (flip x i)) (G.phi x i))
      (fun i => (G.sDeg (flip x i) : Int) + (G.phi x i : Int))
      (hlam _ (by omega)) (Int.natCast_nonneg _) hlocI
      (fun i hi => by
        have hY := (Finset.mem_filter.mp hi).2
        have k1 := G.phi_add_sDeg_flip_le hx i
        have k2 := G.phi_add_sDeg_le hY
        exact c2all_spec h2 _ (by omega) _ (by omega) _ (by omega) (hedge i hi))
  · -- `s = n - 2`
    have hx2 : x ∈ G.Ym (n - 2) := Finset.mem_filter.mpr ⟨hx, hs⟩
    have hc2 : (Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y)).card = 2 := by
      change G.yDeg x = 2; omega
    obtain ⟨p, q, hpq, hNpq⟩ := Finset.card_eq_two.mp hc2
    have hpm : p ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hNpq]; simp
    have hqm : q ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hNpq]; simp
    have hp : flip x p ∈ G.Y := (Finset.mem_filter.mp hpm).2
    have hq : flip x q ∈ G.Y := (Finset.mem_filter.mp hqm).2
    have hφp := G.phi_eq_of_yn2 (by omega) hx2 hpq hp hq
    have hφq := G.phi_eq_of_yn2 (by omega) hx2 hpq.symm hq hp
    rw [flip_comm x q p] at hφq
    have hφ : G.phi x q = G.phi x p := by rw [hφp, hφq]
    have hφ1 : G.phi x p ≤ 1 := by rw [hφp]; split_ifs <;> omega
    have htR2 := G.yn2_twoR_ge_two (by omega) (by omega) hx2 (he x)
    have hev := G.even_twoR x
    have hE0 : G.E0 = ∅ := by
      have := G.E0_card
      rw [hcoil] at this
      exact Finset.card_eq_zero.mp (by simpa using this)
    have hr2 : G.twoR x = 2 → G.phi x p = 1 := by
      intro hr
      have hc := G.yn2_corner_of_twoR_two (by omega) (by omega) hx2 (he x) hr hpq hp hq
      have hcS : flip (flip x p) q ∉ G.S := fun h =>
        hc (Finset.mem_sdiff.mpr ⟨h, by rw [hE0]; exact Finset.notMem_empty _⟩)
      rw [hφp, if_pos (G.mem_Y.mpr hcS)]
    rw [hNpq, Finset.sum_pair hpq, hφ] at hloc
    have hep := hedge p hpm
    have heq := hedge q hqm
    rw [hs] at hep heq
    rw [hφ] at heq
    have k1 := G.phi_add_sDeg_flip_le hx p
    have k2 := G.phi_add_sDeg_flip_le hx q
    have hcy : G.yDeg x = 2 := by omega
    rw [hcy] at hloc
    have hpre : c3pre n (G.sDeg (flip x p)) (G.sDeg (flip x q)) (G.phi x p) = true := by
      unfold c3pre
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨by omega, by omega, fun h => hr2 (by omega)⟩, hep⟩, heq⟩
    have hc := c3all_spec h3 _ (by omega) _ (by omega) _ (by omega) hpre
    have htr : 2 * (n - 2) + 2 - (G.sDeg (flip x p) + G.sDeg (flip x q) + 2 * G.phi x p) =
        G.twoR x := by omega
    unfold c3val at hc
    rw [htr] at hc
    unfold edgeCharge
    rw [hNpq, Finset.sum_pair hpq, hs, hφ]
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
    rw [he] at hb
    have hev := G.even_twoR x
    have hep := hedge p hpm
    rw [hs, hφ0] at hep
    have k1 := G.phi_add_sDeg_flip_le hx p
    have hc := c4all_spec h4 _ (by omega) hep
    have htr : 2 * (n - 1) - G.sDeg (flip x p) = G.twoR x := by omega
    unfold c4val at hc
    rw [htr] at hc
    unfold edgeCharge
    rw [hNp, Finset.sum_singleton, hs, hφ0]
    linarith
  · -- `s = n` is impossible
    exfalso
    have hyn := G.yn_eq_zero (by omega)
      (by simp only [hcoil, Bool.false_eq_true, ↓reduceIte]; omega)
    have hxn : x ∈ G.Ym n := Finset.mem_filter.mpr ⟨hx, hs⟩
    unfold ym at hyn
    rw [Finset.card_eq_zero] at hyn
    rw [hyn] at hxn
    exact Finset.notMem_empty _ hxn

/-- The sum of the charges over `Y` (coils). -/
theorem sum_edgeCharge (T : Table) (hcoil : G.isSnake = false) (hn : 7 ≤ n)
    (h4 : 4 < G.S.card) :
    ∑ x ∈ G.Y, G.edgeCharge T x =
      T.A * ((2 ^ n : Nat) : Int) - T.A * (G.S.card : Int) +
      T.B * ((n - 2 : Nat) : Int) * (G.S.card : Int) + 2 * T.C * (G.S.card : Int) -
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
  have hsd : ∑ x ∈ G.Y, G.sDeg x = (n - 2) * G.S.card := by
    have h : ∑ x ∈ G.Y, G.sDeg x = ∑ m ∈ Finset.range (n + 1), m * G.ym m :=
      G.sum_f_over_Y (fun m => m)
    rw [h, G.shell_deg1 (by omega)]
    simp [hcoil]
  have htr : ∑ x ∈ G.Y, G.twoR x = 2 * G.S.card := by
    have := G.sum_twoR_Y h4
    simpa [hcoil] using this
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
      rw [if_pos (by omega)]
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [if_neg (by omega), zero_mul]
  have hYI : (G.Y.card : Int) = ((2 ^ n : Nat) : Int) - (G.S.card : Int) := by
    rw [← hY]; push_cast; ring
  rw [hsplit, G.sum_edge_antisymm T.g (fun a b p => T.g_antisymm a b p), hsd, htr, hst, hYI]
  push_cast
  ring

end CubeSubgraph

end LeapsInBounds.Proofs.HypercubeShell

namespace LeapsInBounds.Proofs.CoilEdgeLP

open LeapsInBounds.SnakeInTheBox LeapsInBounds.Proofs.HypercubeShell

/-- The general theorem: a table that passes `check n v` proves `c(n) ≤ v`. -/
theorem coilUpperBound_of_check (n v : Nat) (T : Table) (h : check n v T = true) :
    CoilUpperBound n v := by
  obtain ⟨hb, hl, h2, h3, h4⟩ := check_spec h
  obtain ⟨hn, hv4, hve, hE, hK, hKv⟩ := basicOK_spec hb
  intro m c hc
  by_cases hbig : 4 * n < m
  swap; · omega
  have hcard : (CubeSubgraph.ofCoil hc).S.card = m := CubeSubgraph.ofCoil_card hc
  have hsn := CubeSubgraph.ofCoil_isSnake hc
  have hstar := zemor_c5_star_coil hc (by omega) (by omega)
  have hpos : 0 ≤ ∑ x ∈ (CubeSubgraph.ofCoil hc).Y, (CubeSubgraph.ofCoil hc).edgeCharge T x :=
    Finset.sum_nonneg fun x hx =>
      (CubeSubgraph.ofCoil hc).edgeCharge_nonneg T hsn hn (by omega) (lamOK_spec hl) h2 h3 h4 hx
  rw [(CubeSubgraph.ofCoil hc).sum_edgeCharge T hsn hn (by omega), hcard] at hpos
  have hstarI : ((m : Nat) : Int) ≤
      8 * ((∑ k ∈ Finset.range (mStar n + 1), k * (CubeSubgraph.ofCoil hc).ym k : Nat) : Int) := by
    exact_mod_cast hstar
  have hEm := mul_le_mul_of_nonneg_left hstarI hE
  have hb2 : T.K n * (m : Int) ≤ 8 * T.A * ((2 ^ n : Nat) : Int) := by
    unfold Table.K
    linarith
  have hlt : T.K n * (m : Int) < T.K n * ((v + 2 : Nat) : Int) := lt_of_le_of_lt hb2 hKv
  have hm := lt_of_mul_lt_mul_left hlt hK.le
  have heven := coil_even_length hc
  push_cast at hm
  omega

/-! ### The weight tables (integer roundings of LP dual solutions) -/

/-- Weight table for `n = 9` (`K = 6000`, `8A 2^n = 1462272`). -/
def table9 : Table where
  A := 357
  B := -59
  C := 10
  E := 0
  lam := [8, 0, 5, 0, 0, -9, -9]
  bd := [(0, 5, 0, -3), (0, 6, 0, -18), (1, 5, 0, -4), (1, 6, -36, 0), (2, 5, -8, 0),
    (2, 6, -37, 5), (3, 5, -8, 0), (3, 6, -27, 0), (3, 7, 0, -19), (4, 6, -18, 0), (5, 6, -9, 0),
    (5, 7, -29, -9), (6, 7, -10, -9), (6, 8, -19, 0)]

/-- Every coil in `Q_9` has length at most `242`. -/
theorem coil_9_upper : CoilUpperBound 9 242 :=
  coilUpperBound_of_check 9 242 table9 (by decide +kernel)

/-- Weight table for `n = 10` (`K = 59984`, `8A 2^n = 29261824`). -/
def table10 : Table where
  A := 3572
  B := -510
  C := 77
  E := 0
  lam := [75, 74, 75, -4, 0, -123, -76, -76]
  bd := [(0, 5, 0, -11), (0, 6, 0, -34), (0, 7, 0, -178), (1, 5, 0, -14), (1, 6, 0, -51),
    (1, 7, -430, 74), (1, 8, -142, 0), (2, 5, 0, -21), (2, 6, -101, 0), (2, 7, -356, 75),
    (2, 8, 0, -47), (3, 5, -42, 0), (3, 6, -101, 0), (3, 7, -280, 0), (3, 8, -296, 0),
    (4, 5, -42, 0), (4, 6, -25, 0), (4, 7, -204, 0), (4, 8, -202, 0), (5, 7, -127, 0),
    (5, 8, -450, 0), (6, 7, -51, 0), (6, 8, -202, -154), (6, 9, -94, 0), (7, 8, -102, -76),
    (8, 9, -249, 0)]

/-- Every coil in `Q_10` has length at most `486`. -/
theorem coil_10_upper : CoilUpperBound 10 486 :=
  coilUpperBound_of_check 10 486 table10 (by decide +kernel)

/-- Weight table for `n = 11` (`K = 142288`, `8A 2^n = 139411456`). -/
def table11 : Table where
  A := 8509
  B := -1063
  C := 145
  E := 0
  lam := [140, 118, 133, 0, 0, 0, 0, -144, -144]
  bd := [(0, 7, 0, -79), (0, 8, 0, -384), (1, 7, 0, -119), (1, 8, -885, 118), (2, 7, -105, -132),
    (2, 8, -768, 133), (3, 7, -238, 0), (3, 8, -624, 0), (3, 9, 0, -191), (4, 7, -94, 0),
    (4, 8, -479, 0), (5, 8, -335, 0), (5, 9, -481, 0), (6, 8, -191, 0), (6, 9, 0, -96),
    (6, 10, -96, 0), (7, 8, -47, 0), (7, 9, -481, -290), (8, 9, -240, -145), (8, 10, -385, 0)]

/-- Every coil in `Q_11` has length at most `978`. -/
theorem coil_11_upper : CoilUpperBound 11 978 :=
  coilUpperBound_of_check 11 978 table11 (by decide +kernel)

/-- Weight table for `n = 12` (`K = 799966`, `8A 2^n = 1572634624`). -/
def table12 : Table where
  A := 47993
  B := -5325
  C := 653
  E := 470
  lam := [649, 350, 649, 0, 0, -538, -113, -1225, -888, -653]
  bd := [(0, 7, 0, -487), (0, 8, 0, -1049), (0, 9, 0, -1950), (1, 7, 0, -649),
    (1, 8, -2343, -402), (1, 9, -4249, 350), (1, 10, -1486, 0), (2, 7, -1293, -327),
    (2, 8, -3420, 273), (2, 9, -3899, 649), (2, 10, 0, -40), (3, 7, -1947, 0), (3, 8, -3147, 0),
    (3, 9, -3246, 0), (3, 10, -2792, 0), (4, 7, -1947, 0), (4, 8, -2259, 0), (4, 9, -2593, 0),
    (4, 10, -40, -1306), (5, 7, -722, 0), (5, 8, -1371, 0), (5, 9, -1940, 0), (5, 10, -4099, 0),
    (6, 8, -482, 0), (6, 9, -1287, 0), (6, 10, -1346, -1306), (6, 11, -140, 0), (7, 9, -633, 0),
    (7, 10, -5405, 0), (8, 10, -3071, -888), (8, 11, -1446, 0), (9, 10, -1326, -653),
    (10, 11, -2752, 0)]

/-- Every coil in `Q_12` has length at most `1964`. -/
theorem coil_12_upper : CoilUpperBound 12 1964 :=
  coilUpperBound_of_check 12 1964 table12 (by decide +kernel)

/-- Weight table for `n = 13` (`K = 1897068`, `8A 2^n = 7481982976`). -/
def table13 : Table where
  A := 114166
  B := -11405
  C := 1312
  E := 1092
  lam := [1303, 622, 1291, 283, 0, 0, 0, -439, 0, -1835, -1291]
  bd := [(0, 9, 0, -2612), (0, 10, 0, -4288), (1, 9, -7603, -117), (1, 10, -9197, 622),
    (2, 9, -8759, 922), (2, 10, -8575, 1291), (3, 9, -7837, 283), (3, 10, -7284, 149),
    (3, 11, 0, -806), (4, 9, -6002, 0), (4, 10, -5992, 0), (5, 9, -4167, 0), (5, 10, -4701, 0),
    (5, 11, -806, -2624), (6, 9, -2332, 0), (6, 10, -3410, 0), (7, 9, -497, 0),
    (7, 10, -2118, 0), (7, 11, -6054, 0), (8, 10, -827, 0), (8, 11, -403, -1312),
    (8, 12, -1715, 0), (9, 11, -6054, -2624), (10, 11, -3027, -1312), (10, 12, -4339, 0)]

/-- Every coil in `Q_13` has length at most `3942`. -/
theorem coil_13_upper : CoilUpperBound 13 3942 :=
  coilUpperBound_of_check 13 3942 table13 (by decide +kernel)

/-- Weight table for `n = 14` (`K = 1066848`, `8A 2^n = 8436187136`). -/
def table14 : Table where
  A := 64363
  B := -5842
  C := 610
  E := 872
  lam := [596, 55, 596, 0, 44, -176, 0, -668, -289, -1269, -610, -610]
  bd := [(0, 9, 0, -946), (0, 10, 0, -522), (0, 11, 0, -2221), (1, 9, -1977, -602),
    (1, 10, 0, -783), (1, 11, -4497, 55), (1, 12, -1490, 0), (2, 9, -4318, 267),
    (2, 10, -1566, 0), (2, 11, -4442, 596), (3, 9, -3785, 0), (3, 10, -1566, 0),
    (3, 11, -3832, 0), (3, 12, -2710, 0), (4, 9, -3785, 44), (4, 10, -956, 0), (4, 11, -3222, 0),
    (4, 12, -873, 0), (5, 9, -2515, 0), (5, 10, -346, 0), (5, 11, -2612, 0), (5, 12, -3929, 0),
    (6, 9, -1246, 0), (6, 11, -2003, 0), (6, 12, -873, -1220), (7, 11, -1393, 0),
    (7, 12, -5149, 0), (8, 11, -783, 0), (8, 12, -2093, -1220), (8, 13, -617, 0),
    (9, 11, -173, 0), (9, 12, -6368, 0), (10, 12, -3312, -1220), (10, 13, -1836, 0),
    (11, 12, -1656, -610), (12, 13, -3056, 0)]

/-- Every coil in `Q_14` has length at most `7906`. -/
theorem coil_14_upper : CoilUpperBound 14 7906 :=
  coilUpperBound_of_check 14 7906 table14 (by decide +kernel)

/-- Weight table for `n = 15` (`K = 1897086`, `8A 2^n = 30064771072`). -/
def table15 : Table where
  A := 114688
  B := -9537
  C := 946
  E := 2870
  lam := [931, -250, 908, 0, 0, 0, 0, -30, 0, -837, -940, -905, -908]
  bd := [(0, 9, 0, -402), (0, 10, 0, -1410), (0, 11, 0, -845), (0, 12, 0, -3596),
    (1, 9, 0, -503), (1, 10, 0, -1880), (1, 11, 0, -1268), (1, 12, -7192, 0), (2, 9, 0, -670),
    (2, 10, -5903, 132), (2, 11, -2536, 0), (2, 12, -7192, 908), (3, 9, 0, -1005),
    (3, 10, -5639, 0), (3, 11, -2536, 0), (3, 12, -6283, 0), (4, 9, -2011, 0), (4, 10, -5639, 0),
    (4, 11, -1631, 0), (4, 12, -5375, 0), (5, 9, -2011, 0), (5, 10, -4699, 0), (5, 11, -726, 0),
    (5, 12, -4466, 0), (5, 13, -1741, 0), (6, 9, -1173, 0), (6, 10, -3759, 0), (6, 12, -3558, 0),
    (7, 9, -336, 0), (7, 10, -2819, 0), (7, 12, -2650, 0), (7, 13, -3604, -30),
    (8, 10, -1880, 0), (8, 12, -1741, 0), (9, 10, -940, 0), (9, 12, -833, 0),
    (9, 13, -4689, -837), (10, 13, -871, -946), (10, 14, -1817, 0), (11, 13, -6513, -905),
    (12, 13, -2801, -908), (12, 14, -3709, 0)]

/-- Every coil in `Q_15` has length at most `15846`. -/
theorem coil_15_upper : CoilUpperBound 15 15846 :=
  coilUpperBound_of_check 15 15846 table15 (by decide +kernel)
end LeapsInBounds.Proofs.CoilEdgeLP
