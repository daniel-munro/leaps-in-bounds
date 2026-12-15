module

public import LeapsInBounds.Statements.Radical
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card

/-!
# Ramsey multiplicity constants of complete graphs

Formal statements of bounds on the Ramsey multiplicity constant `c_t`: the
limit, as `n → ∞`, of the fewest monochromatic `K_t` in a red/blue coloring of
the edges of `K_n`, as a fraction of `C(n, t)`. A coloring is a graph `G` on
`Fin n`, its edges red and the edges of its complement blue, so the
monochromatic `K_t` are the `t`-cliques of `G` and of `Gᶜ`.

The fewest monochromatic `K_t`, as a fraction of `C(n, t)`, is non-decreasing
in `n` (averaging over the subsets of `n - 1` vertices), so the limit exists.
The bounds are stated for the lower limit, which is then the limit: a lower
bound `a` says that for each `ε > 0`, every coloring of `K_n` with `n` large
enough has at least `(a - ε) C(n, t)` monochromatic `K_t`, and an upper bound
`a` that for each `ε > 0` there are colorings of `K_n` with at most
`(a + ε) C(n, t)` of them for arbitrarily large `n`.

Bounds are stated for values that are sums of rational multiples of square
roots (see `LeapsInBounds.radical`), including rationals such as
`\frac{4551721}{150994944}`. A certificate for `ramsey-multiplicity-{t}` with
lower bound `radical terms d` must prove `RadicalLowerBound t terms d`, and one
with that upper bound must prove `RadicalUpperBound t terms d`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.RamseyMultiplicity

open SimpleGraph

/-- The number of monochromatic `K_t` in the coloring of `K_n` with the edges
of `G` red and the others blue: the `t`-cliques of `G` and of `Gᶜ`. -/
noncomputable def monochromatic {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : ℕ :=
  (G.cliqueSet t).ncard + (Gᶜ.cliqueSet t).ncard

/-- `c_t ≥ a`: for each `ε > 0`, every coloring of `K_n` with `n` large
enough has at least `(a - ε) C(n, t)` monochromatic `K_t`. -/
def LowerBound (t : ℕ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
    (a - ε) * (n.choose t : ℝ) ≤ monochromatic G t

/-- `c_t ≤ a`: for each `ε > 0` and each `N`, some coloring of `K_n` with
`n ≥ N` has at most `(a + ε) C(n, t)` monochromatic `K_t`. -/
def UpperBound (t : ℕ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
    (monochromatic G t : ℝ) ≤ (a + ε) * (n.choose t : ℝ)

/-- `c_t ≥ radical terms d`. -/
def RadicalLowerBound (t : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound t (radical terms d)

/-- `c_t ≤ radical terms d`. -/
def RadicalUpperBound (t : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound t (radical terms d)

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {t : ℕ} {a b : ℝ} (hl : LowerBound t a)
    (hu : UpperBound t b) : a ≤ b := by
  by_contra h
  push Not at h
  set ε := (a - b) / 3 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨N, hN⟩ := hl ε hε0
  obtain ⟨n, hn, G, hG⟩ := hu ε hε0 (max N t)
  have hlow := hN n (le_of_max_le_left hn) G
  have hpos : (0 : ℝ) < n.choose t := by
    exact_mod_cast Nat.choose_pos (le_of_max_le_right hn)
  have : (a - ε) * (n.choose t : ℝ) ≤ (b + ε) * (n.choose t : ℝ) := hlow.trans hG
  have := le_of_mul_le_mul_right this hpos
  rw [hε] at this
  linarith

end LeapsInBounds.RamseyMultiplicity
