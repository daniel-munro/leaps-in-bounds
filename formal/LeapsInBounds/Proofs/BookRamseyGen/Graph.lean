module

public import LeapsInBounds.Statements.BookRamsey
public import LeapsInBounds.Proofs.BookRamseyGen.Core
public import Mathlib.Tactic

/-!
# R(B_m, B_n) <= N, generic cell: graph-side quantities

Indicator sums for colours, codegrees and deficits of a graph, and the pair identity.
For an ordered pair `u ≠ v` the four page counts `(cR, cB, RB, BR)` are those of `Prof.counts` at its degrees,
colour and deficit. Style follows `LeapsInBounds.Proofs.BookRamseyGap34`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Red indicator. -/
def ar (u w : V) : ℤ := if G.Adj u w then 1 else 0
/-- Blue indicator (zero on the diagonal). -/
def ab (u w : V) : ℤ := (if w = u then 0 else 1) - ar G u w

def degR (u : V) : ℤ := ∑ w, ar G u w
def cRR (u v : V) : ℤ := ∑ w, ar G u w * ar G v w
def cBB (u v : V) : ℤ := ∑ w, ab G u w * ab G v w
def cRB (u v : V) : ℤ := ∑ w, ar G u w * ab G v w
def cBR (u v : V) : ℤ := ∑ w, ab G u w * ar G v w

omit [Cell] [Fintype V] [DecidableEq V] in
theorem ar_self (u : V) : ar G u u = 0 := by simp [ar]
omit [Cell] [Fintype V] in
theorem ab_self (u : V) : ab G u u = 0 := by simp [ab, ar]
omit [Cell] [Fintype V] [DecidableEq V] in
theorem ar_symm (u v : V) : ar G u v = ar G v u := by simp [ar, G.adj_comm]

omit [Cell] in
/-- The four page counts of a pair partition the other vertices. -/
theorem page_partition {u v : V} (ne : u ≠ v) :
    cRR G u v + cBB G u v + cRB G u v + cBR G u v = Fintype.card V - 2 := by
  have point (w : V) : ar G u w * ar G v w + ab G u w * ab G v w + ar G u w * ab G v w +
      ab G u w * ar G v w = 1 - (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
    by_cases hu : w = u
    · subst w; simp [ab, ar, ne]
    by_cases hv : w = v
    · subst w; simp [ab, ar, ne.symm]
    simp only [ab, hu, hv, ite_false]
    ring
  simp only [cRR, cBB, cRB, cBR, ← sum_add_distrib, point, sum_sub_distrib, sum_ite_eq', mem_univ,
    ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

omit [Cell] in
theorem red_split (u v : V) : cRR G u v + cRB G u v = degR G u - ar G u v := by
  have point (w : V) : ar G u w * ar G v w + ar G u w * ab G v w =
      ar G u w - (if w = v then ar G u v else 0) := by
    by_cases hv : w = v
    · subst w; simp [ab, ar_self]
    simp only [ab, hv, ite_false]; ring
  simp only [cRR, cRB, degR, ← sum_add_distrib, point, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

omit [Cell] in
theorem red_split' (u v : V) : cRR G u v + cBR G u v = degR G v - ar G u v := by
  have point (w : V) : ar G u w * ar G v w + ab G u w * ar G v w =
      ar G v w - (if w = u then ar G v u else 0) := by
    by_cases hu : w = u
    · subst w; simp [ab, ar_self]
    simp only [ab, hu, ite_false]; ring
  simp only [cRR, cBR, degR, ← sum_add_distrib, point, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true,
    ar_symm G v u]

/-- Codegree deficit of a pair: `6 - cR` on red pairs, `10 - cB` on blue pairs, `0` on the diagonal. -/
def tdef (u v : V) : ℤ := ar G u v * ((CR : ℤ) - cRR G u v) + ab G u v * ((CB : ℤ) - cBB G u v)

omit [Cell] [Fintype V] in
theorem ab_of_ne {u v : V} (ne : u ≠ v) : ab G u v = 1 - ar G u v := by
  simp [ab, Ne.symm ne]

/-- Page counts of a red pair, in terms of degrees and the deficit. -/
theorem counts_red {u v : V} (ne : u ≠ v) (adj : G.Adj u v) :
    cRR G u v = (CR : ℤ) - tdef G u v ∧
    cBB G u v = Fintype.card V - degR G u - degR G v + cRR G u v ∧
    cRB G u v = degR G u - 1 - cRR G u v ∧ cBR G u v = degR G v - 1 - cRR G u v := by
  have h1 : ar G u v = 1 := by simp [ar, adj]
  have h2 : ab G u v = 0 := by rw [ab_of_ne G ne, h1]; ring
  have p := page_partition G ne
  have r1 := red_split G u v
  have r2 := red_split' G u v
  rw [h1] at r1 r2
  refine ⟨by simp only [tdef, h1, h2]; ring, by linarith, by linarith, by linarith⟩

/-- Page counts of a blue pair, in terms of degrees and the deficit. -/
theorem counts_blue {u v : V} (ne : u ≠ v) (nadj : ¬ G.Adj u v) :
    cBB G u v = (CB : ℤ) - tdef G u v ∧
    cRR G u v = degR G u + degR G v + 2 - Fintype.card V + cBB G u v ∧
    cRB G u v = degR G u - cRR G u v ∧ cBR G u v = degR G v - cRR G u v := by
  have h1 : ar G u v = 0 := by simp [ar, nadj]
  have h2 : ab G u v = 1 := by rw [ab_of_ne G ne, h1]; ring
  have p := page_partition G ne
  have r1 := red_split G u v
  have r2 := red_split' G u v
  rw [h1] at r1 r2
  refine ⟨by simp only [tdef, h1, h2]; ring, by linarith, by linarith, by linarith⟩

/-- The pair identity against the computational core: for `u ≠ v` with degrees as in the profile, the four
page counts are `Prof.counts` at the classes, the colour and the deficit. -/
theorem counts_eq (p : Prof) (cl : V → ℕ) (hdeg : ∀ u, degR G u = p.d (cl u))
    (hN : (Fintype.card V : ℤ) = NV) {u v : V} (ne : u ≠ v) (t : ℕ) (ht : (t : ℤ) = tdef G u v) :
    p.counts (cl u) (cl v) (if G.Adj u v then 1 else 0) t =
      (cRR G u v, cBB G u v, cRB G u v, cBR G u v) := by
  by_cases adj : G.Adj u v
  · obtain ⟨a1, a2, a3, a4⟩ := counts_red G ne adj
    simp only [adj, ite_true, Prof.counts, ← hdeg, ← hN, ht]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> linarith
  · obtain ⟨a1, a2, a3, a4⟩ := counts_blue G ne adj
    simp only [adj, ite_false, Prof.counts]
    rw [ite_eq_right (by decide : ¬ ((0 : ℕ) = 1))]
    simp only [← hdeg, ← hN, ht]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> linarith

end LeapsInBounds.Proofs.BookRamseyGen
