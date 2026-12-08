module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod

/-!
# Zarankiewicz numbers

Formal statements of bounds on the Zarankiewicz number `z(n; t)`: the largest
number of `1`s in an `n × n` matrix of `0`s and `1`s with no `t × t` submatrix
of `1`s, on any `t` rows and any `t` columns. Equivalently, the most edges in a
bipartite graph with two parts of `n` vertices and no complete bipartite
subgraph `K_{t,t}`.

A certificate for `zarankiewicz-{n}-{t}` with lower bound `k` must prove
`LowerBound n t k`, and one with upper bound `k` must prove `UpperBound n t k`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.Zarankiewicz

/-- `M` has a `t × t` submatrix of `true`s: on some `t` rows and `t` columns. -/
def HasAllOnes {n : ℕ} (t : ℕ) (M : Fin n → Fin n → Bool) : Prop :=
  ∃ rows cols : Finset (Fin n), rows.card = t ∧ cols.card = t ∧
    ∀ r ∈ rows, ∀ c ∈ cols, M r c = true

/-- The number of `true` entries of `M`. -/
def ones {n : ℕ} (M : Fin n → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true).card

/-- `z(n; t) ≥ k`: some `n × n` matrix with no `t × t` submatrix of `true`s has
at least `k` `true` entries. -/
def LowerBound (n t k : ℕ) : Prop :=
  ∃ M : Fin n → Fin n → Bool, ¬ HasAllOnes t M ∧ k ≤ ones M

/-- `z(n; t) ≤ k`: every `n × n` matrix with no `t × t` submatrix of `true`s has
at most `k` `true` entries. -/
def UpperBound (n t k : ℕ) : Prop :=
  ∀ M : Fin n → Fin n → Bool, ¬ HasAllOnes t M → ones M ≤ k

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {n t k l : ℕ} (hl : LowerBound n t k)
    (hu : UpperBound n t l) : k ≤ l := by
  obtain ⟨M, hM, hk⟩ := hl
  exact hk.trans (hu M hM)

end LeapsInBounds.Zarankiewicz
