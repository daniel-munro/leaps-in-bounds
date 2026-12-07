module

public import LeapsInBounds.Statements.BookRamsey
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.ZMod

/-!
# Book Ramsey upper bounds at gap two

Proves `R(B_{n-2}, B_n) ≤ 4n - 3` whenever `n ≥ 3` and `4n + 1` has an odd prime
divisor `q ≠ 5`.

- General theorem: L. Dai and Q. Lin, *Book Ramsey numbers via algebraic
  constructions*, arXiv:2606.07214, Theorem 1.2 (§4.1).
- Modular nilpotence-trace step: J. Kalfus and B. Lidický, *An automated proof
  that R(B_8, B_{10}) = 37*, arXiv:2606.05629 (ancillary Lean formalization).
-/

namespace LeapsInBounds.Proofs.BookRamseyGap2
open Finset LeapsInBounds.BookRamsey

section Helpers
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def a (i j : V) : ℤ := if G.Adj i j then 1 else 0
private def d (i : V) := ∑ j, a G i j
private def c (i j : V) := ∑ k, a G i k * a G j k

omit [DecidableEq V] in
private theorem count (i j : V) :
    c G i j = (#(univ.filter (fun k => G.Adj i k ∧ G.Adj j k)) : ℤ) := by
  simp only [c, a, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp_all

omit [DecidableEq V] in
private theorem cap {m : ℕ} (avoid : ¬ HasBook G m) {i j} (edge : G.Adj i j) :
    c G i j < m := by
  rw [count]
  by_contra! h
  obtain ⟨s, hs, hm⟩ := exists_subset_card_eq (Nat.cast_le.mp h)
  exact avoid ⟨i, j, edge, s, hm, fun k hk => (mem_filter.mp (hs hk)).2⟩

private theorem blue_count {i j : V} (ne : i ≠ j) (na : ¬ G.Adj i j) :
    c Gᶜ i j = Fintype.card V - (2 : ℤ) - d G i - d G j + c G i j := by
  have point (k : V) : a Gᶜ i k * a Gᶜ j k =
      1 - (if k = i then 1 else 0) - (if k = j then 1 else 0) -
      a G i k - a G j k + a G i k * a G j k := by
    by_cases hi : k = i
    · subst k; simp [a, SimpleGraph.compl_adj, ne, ne.symm, na, G.adj_comm j i]
    by_cases hj : k = j
    · subst k; simp [a, SimpleGraph.compl_adj, ne, ne.symm, na]
    simp only [a, SimpleGraph.compl_adj]
    split_ifs <;> simp_all
  simp [c, d, point, sum_add_distrib, sum_sub_distrib]
  ring

omit [DecidableEq V] in
/-- Reversing the order of the three vertex sums counts walks of length two
by their middle vertex. -/
private theorem walk_sum : ∑ i, ∑ j, c G i j = ∑ k, d G k ^ 2 := by
  unfold c
  simp_rw [sum_comm (f := fun j k => a G _ k * a G j k), ← mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp_rw [show ∀ i, a G i k = a G k i by intro i; simp [a, G.adj_comm i k]]
  rw [← sum_mul, pow_two, d]

/-- Red codegree budget, with edge cap t and nonedge offset b = |V| − 2 − blue cap. -/
private def budget (t b : ℤ) (i j : V) : ℤ :=
  (if j = i then d G i else 0) + t * a G i j +
  (d G i + d G j - b) * a Gᶜ i j

private theorem budget_ge {t u : ℕ}
    (red : ¬ HasBook G (t+1)) (blue : ¬ HasBook Gᶜ (u+1)) (i j : V) :
    c G i j ≤ budget G t (Fintype.card V - 2 - u) i j := by
  by_cases h : i = j
  · subst j
    have hh (k : V) : a G i k * a G i k = a G i k := by simp [a]
    simp only [c, hh]
    change d G i ≤ _
    simp [budget, a]
  by_cases e : G.Adj i j
  · have hc := cap G red e
    simp [budget, a, e, SimpleGraph.compl_adj, Ne.symm h]
    omega
  · have hc := cap Gᶜ blue (show Gᶜ.Adj i j from ⟨h,e⟩)
    rw [blue_count G h e] at hc
    simp [budget, a, h, Ne.symm h, e, SimpleGraph.compl_adj]
    push_cast at hc
    omega

private theorem blue_degree (i : V) : d Gᶜ i = Fintype.card V - 1 - d G i := by
  have point (j : V) : a Gᶜ i j = 1 - (if j = i then 1 else 0) - a G i j := by
    by_cases h : j = i
    · subst j; simp [a]
    by_cases e : G.Adj i j <;> simp [a, SimpleGraph.compl_adj, h, Ne.symm h, e]
  simp [d, point, sum_sub_distrib]

private theorem budget_sum (t b : ℤ) : ∑ i, ∑ j, budget G t b i j =
    ∑ i, (d G i + t * d G i + (2*d G i - b) * d Gᶜ i) := by
  have swap : (∑ i, ∑ j, d G j * a Gᶜ i j) = ∑ i, d G i * d Gᶜ i := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    congr! 2 with i
    simp [d, a, Gᶜ.adj_comm _ i]
  unfold d at swap
  unfold budget
  simp only [sub_mul, add_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ,
    ite_true, swap, ← mul_sum, d, two_mul]

/-- The degree penalty and every ordered pair's unused budget sum to zero.
Both summands are nonnegative, so all caps are attained. -/
private theorem saturation {t : ℕ} (size : Fintype.card V = 4*t+9)
    (red : ¬ HasBook G (t+1)) (blue : ¬ HasBook Gᶜ (t+3)) :
    (∀ i, d G i = 2*t+4) ∧ ∀ i j, c G i j = budget G t (3*t+5) i j := by
  let e i := d G i - (2*t+4)
  have pos (i : V) : 0 ≤ 3*e i^2 + 2*e i := by
    by_cases h : e i < 0
    · have : e i ≤ -1 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show e i ≤ 0 by omega) (show e i+1 ≤ 0 by omega)]
    · nlinarith [sq_nonneg (e i)]
  have slack := budget_ge G (u := t+2) red blue
  rw [size] at slack
  push_cast at slack
  have adjust : (4 : ℤ)*t+9-2-(t+2) = 3*t+5 := by ring
  rw [adjust] at slack
  have ident : (∑ i, (3*e i^2 + 2*e i)) + (∑ i, ∑ j, (budget G t (3*t+5) i j - c G i j)) = 0 := by
    simp_rw [sum_sub_distrib]
    rw [budget_sum, walk_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    rw [blue_degree, size]
    dsimp [e]
    ring
  have nonneg (i : V) := sum_nonneg (fun j (_ : j ∈ univ) => sub_nonneg.mpr (slack i j))
  have z := sum_nonneg (fun i (_ : i ∈ univ) => pos i)
  have w := sum_nonneg (fun i (_ : i ∈ univ) => nonneg i)
  constructor
  · intro i
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => pos j)).mp (by omega) i (mem_univ i)
    have : e i = 0 := by
      by_cases h : e i ≤ -1
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show e i ≤ 0 by omega) (show e i+1 ≤ 0 by omega)]
      · nlinarith [sq_nonneg (e i), show 0 ≤ e i by omega]
    dsimp [e] at this
    omega
  · intro i j
    have hi := (sum_eq_zero_iff_of_nonneg (fun k _ => nonneg k)).mp (by omega) i (mem_univ i)
    have hj := (sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (slack i k))).mp hi j (mem_univ j)
    omega

omit [DecidableEq V] in
/-- For H = 4A - J the square counts two-step walks, with a correction
from each endpoint's degree. -/
private theorem square_entry (i j : V) :
    let H := Matrix.of (fun x y => 4 * a G x y - 1)
    (H * H) i j = 16 * c G i j - 4 * d G i - 4 * d G j + Fintype.card V := by
  dsimp only
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have term (k : V) : (4 * a G i k - 1) * (4 * a G k j - 1) =
      16 * (a G i k * a G j k) - 4 * a G i k - 4 * a G j k + 1 := by
    rw [show a G k j = a G j k by simp [a, G.adj_comm k j]]
    ring
  simp [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, c, d]

private theorem obstruction {t q : ℕ} (size : Fintype.card V = 4*t+9)
    (red : ¬ HasBook G (t+1)) (blue : ¬ HasBook Gᶜ (t+3))
    (prime : q.Prime) (odd : q ≠ 2) (five : q ≠ 5) (dvd : q ∣ 4*t+13) : False := by
  have : Fact q.Prime := ⟨prime⟩
  obtain ⟨deg, sat⟩ := saturation G size red blue
  let H := Matrix.of (fun x y => 4 * a G x y - 1)
  let M := H + (6 : ℤ) • (1 : Matrix V V ℤ)
  have sq (i j) : (M * M) i j = (4*(t : ℤ)+13) * (if i = j then 5 else 1) := by
    simp only [M, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (H * H) i j = _ from square_entry G i j, sat, size]
    simp only [budget, deg, H, Matrix.of_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    by_cases h : i = j
    · subst j; simp [a]; ring
    · by_cases e : G.Adj i j <;> simp [a, SimpleGraph.compl_adj, h, Ne.symm h, e] <;> ring
  let N := M.map (Int.castRingHom (ZMod q))
  have vanish : ((4*t+13 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dvd
  have nil : IsNilpotent N := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    change (M.map _) * (M.map _) = _
    rw [← Matrix.map_mul]
    ext i j
    simp only [Matrix.map_apply, sq, map_mul, Matrix.zero_apply]
    push_cast at vanish
    simp [vanish]
  have tr := (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  have diag (i : V) : N i i = 5 := by
    change ((M i i : ℤ) : ZMod q) = 5
    have : M i i = 5 := by simp only [M, H, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.of_apply, a, G.loopless.irrefl, ite_false, smul_eq_mul]; decide
    rw [this]; norm_num
  change ∑ i, N i i = 0 at tr
  simp only [diag, sum_const, card_univ, size, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at tr
  have bad : (20 : ZMod q) = 0 := by
    push_cast at vanish
    linear_combination 5 * vanish - tr
  have divides : q ∣ 2*2*5 := (ZMod.natCast_eq_zero_iff 20 q).mp (by exact_mod_cast bad)
  rcases prime.dvd_mul.mp divides with h | h
  · rcases prime.dvd_mul.mp h with h | h <;> exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  · exact five ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp h)

end Helpers

/-- The discriminant-prime case of Dai and Lin's book Ramsey upper bound. -/
private theorem upperBound_sub_two (n q : ℕ) (hn : 3 ≤ n) (hq : q.Prime) (hodd : q ≠ 2)
    (h5 : q ≠ 5) (hdvd : q ∣ 4*n+1) : UpperBound (n-2) n (4*n-3) := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t, n = t+3 := ⟨n-3, by omega⟩
  intro G
  by_contra! h
  exact obstruction G (t := t) (by simp; omega) (by simpa using h.1) h.2 hq hodd h5
    (by convert hdvd using 1)

public section

theorem upper_1_3 : UpperBound 1 3 9 :=
  upperBound_sub_two 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem upper_2_4 : UpperBound 2 4 13 :=
  upperBound_sub_two 4 17 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem upper_3_5 : UpperBound 3 5 17 :=
  upperBound_sub_two 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem upper_5_7 : UpperBound 5 7 25 :=
  upperBound_sub_two 7 29 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem upper_6_8 : UpperBound 6 8 29 :=
  upperBound_sub_two 8 3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem upper_7_9 : UpperBound 7 9 33 :=
  upperBound_sub_two 9 37 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem upper_8_10 : UpperBound 8 10 37 :=
  upperBound_sub_two 10 41 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem upper_9_11 : UpperBound 9 11 41 :=
  upperBound_sub_two 11 3 (by decide) (by decide) (by decide) (by decide) (by decide)

end

end LeapsInBounds.Proofs.BookRamseyGap2
