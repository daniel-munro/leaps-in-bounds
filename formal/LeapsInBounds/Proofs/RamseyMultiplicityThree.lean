module

public import LeapsInBounds.Statements.RamseyMultiplicity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# The lower bound in Goodman's triangle theorem

Assign opposite signs to the two colors, with zero on the diagonal. The
three products of incident signs distinguish monochromatic triangles from
mixed ones. Summing over ordered triples gives a square for every vertex,
once the terms with repeated vertices have been removed.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RamseyMultiplicityThree

open Finset SimpleGraph RamseyMultiplicity

noncomputable section
open scoped Classical

variable {n : ℕ}

private def triple (u : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {u.1, u.2.1, u.2.2}

/-- Every unordered triple occurs in six orders. -/
private theorem six_orders (s : Finset (Fin n)) (hs : s.card = 3) :
    (univ.filter fun u => triple u = s).card = 6 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
  have h : (univ.filter fun u => triple u = {a,b,c}) =
      {(a,b,c), (a,c,b), (b,a,c), (b,c,a), (c,a,b), (c,b,a)} := by
    apply Finset.ext
    rintro ⟨x,y,z⟩
    rw [Finset.mem_filter, and_iff_right (mem_univ _)]
    simp only [triple, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · intro he
      have ha : a ∈ ({x,y,z} : Finset (Fin n)) := by rw [he]; simp
      have hb : b ∈ ({x,y,z} : Finset (Fin n)) := by rw [he]; simp
      have hc : c ∈ ({x,y,z} : Finset (Fin n)) := by rw [he]; simp
      simp only [mem_insert, mem_singleton] at ha hb hc
      grind
    · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;>
        ext v <;> simp only [mem_insert, mem_singleton] <;> tauto
  rw [h]
  simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

private def tri (G : SimpleGraph (Fin n)) (x y z : Fin n) : ℝ :=
  if G.Adj x y ∧ G.Adj x z ∧ G.Adj y z then 1 else 0

private theorem sum_tri (G : SimpleGraph (Fin n)) :
    (∑ x, ∑ y, ∑ z, tri G x y z) = 6 * ((G.cliqueSet 3).ncard : ℝ) := by
  let C := G.cliqueFinset 3
  have aux (u : Fin n × Fin n × Fin n) :
      tri G u.1 u.2.1 u.2.2 = ∑ s ∈ C, if triple u = s then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_eq]
    simp [C, mem_cliqueFinset_iff, triple, is3Clique_triple_iff, tri]
  have hc : C.card = (G.cliqueSet 3).ncard := by
    rw [← coe_cliqueFinset, Set.ncard_coe_finset]
  calc
    _ = ∑ u : Fin n × Fin n × Fin n, tri G u.1 u.2.1 u.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ s ∈ C, (6 : ℝ) := by
      simp_rw [aux]
      rw [sum_comm]
      refine sum_congr rfl fun s hs => ?_
      have h := (mem_cliqueFinset_iff.mp hs).card_eq
      rw [← sum_filter, sum_const, six_orders s h]
      norm_num
    _ = _ := by rw [sum_const, hc, nsmul_eq_mul, mul_comm]

def sign (G : SimpleGraph (Fin n)) (x y : Fin n) : ℝ :=
  if x = y then 0 else if G.Adj x y then 1 else -1

private def hit (x y : Fin n) : ℝ := if x = y then 1 else 0

/-- The diagonal correction is two for exactly two equal vertices and
one when all three coincide. -/
private theorem local_count (G : SimpleGraph (Fin n)) (x y z : Fin n) :
    4 * (tri G x y z + tri Gᶜ x y z) =
    1 + sign G x y * sign G x z + sign G y x * sign G y z + sign G z x * sign G z y
      - 2 * (hit x y + hit x z + hit y z) + 5 * (hit x y * hit x z) := by
  have symm_sign (i j : Fin n) : sign G j i = sign G i j := by
    simp only [sign, show j = i ↔ i = j from eq_comm, show G.Adj j i ↔ G.Adj i j from G.adj_comm j i]
  rw [symm_sign x y, symm_sign x z, symm_sign y z]
  by_cases hxy : x = y
  · subst y
    by_cases hxz : x = z
    · subst z
      norm_num [tri, sign, hit]
    · by_cases e : G.Adj x z <;> norm_num [tri, sign, hit, hxz, e]
  by_cases hxz : x = z
  · subst z
    have h : G.Adj y x ↔ G.Adj x y := G.adj_comm y x
    by_cases e : G.Adj x y <;> norm_num [tri, sign, hit, hxy, Ne.symm hxy, h, e]
  by_cases hyz : y = z
  · subst z
    by_cases e : G.Adj x y <;> norm_num [tri, sign, hit, hxy, e]
  by_cases a : G.Adj x y <;> by_cases b : G.Adj x z <;> by_cases c : G.Adj y z <;>
    norm_num [tri, sign, hit, compl_adj, hxy, hxz, hyz, a, b, c]

/-- Signed red minus blue degree at x. -/
def imbalance (G : SimpleGraph (Fin n)) (x : Fin n) : ℝ := ∑ y, sign G x y

/-- Finite form, with the full degree-imbalance remainder. -/
theorem exact_count (G : SimpleGraph (Fin n)) :
    24 * (monochromatic G 3 : ℝ) =
      (n : ℝ) * (n - 1 : ℝ) * (n - 5 : ℝ) + 3 * ∑ x, imbalance G x ^ 2 := by
  have first : (∑ x, ∑ y, ∑ z, sign G x y * sign G x z) = ∑ x, imbalance G x ^ 2 := by
    simp only [imbalance, sq, sum_mul_sum]
  have second : (∑ x, ∑ y, ∑ z, sign G y x * sign G y z) = ∑ y, imbalance G y ^ 2 := by
    rw [sum_comm]
    exact first
  have third : (∑ x, ∑ y, ∑ z, sign G z x * sign G z y) = ∑ z, imbalance G z ^ 2 := by
    have swap (x : Fin n) : (∑ y, ∑ z, sign G z x * sign G z y) =
        ∑ z, ∑ y, sign G z x * sign G z y := sum_comm
    simp_rw [swap]
    rw [sum_comm]
    exact first
  have total := congrArg (fun f : Fin n → Fin n → Fin n → ℝ => ∑ x, ∑ y, ∑ z, f x y z)
    (funext fun x => funext fun y => funext fun z => local_count G x y z)
  simp only [sum_sub_distrib, sum_add_distrib] at total
  rw [first, second, third] at total
  simp only [← mul_sum, sum_add_distrib, sum_tri] at total
  simp [hit] at total
  unfold monochromatic
  push_cast
  linarith

private theorem choose_three (hn : 3 ≤ n) :
    6 * (n.choose 3 : ℝ) = (n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) := by
  have eq : 6 * n.choose 3 = (n - 2) * ((n - 1) * n) := by
    rw [← show Nat.factorial 3 = 6 from rfl, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]
  have eq' := congrArg (fun a : ℕ => (a : ℝ)) eq
  push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)] at eq'
  linarith

theorem lower : RadicalLowerBound 3 [(1, 1)] 4 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / (4 * ε) + 2)
  refine ⟨max 3 N, ?_⟩
  intro n hn G
  obtain ⟨h3, hlarge⟩ := max_le_iff.mp hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have h : 3 / (4 * ε) < (n : ℝ) - 2 := by
    have hh : (N : ℝ) ≤ n := by exact_mod_cast hlarge
    linarith
  have hε' := (div_lt_iff₀ (by positivity : 0 < 4 * ε)).mp h
  have rem : 0 ≤ ∑ x, imbalance G x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have err := mul_le_mul_of_nonneg_left hε'.le
    (by have : (1 : ℝ) ≤ n := by linarith
        exact mul_nonneg (by positivity : (0 : ℝ) ≤ n) (sub_nonneg.mpr this))
  have target : radical [(1, 1)] 4 = (1 : ℝ) / 4 := by norm_num [radical]
  rw [target]
  linarith only [exact_count G, rem, err, choose_three h3,
    congrArg (fun a : ℝ => ε * a) (choose_three h3)]

end

end LeapsInBounds.Proofs.RamseyMultiplicityThree
