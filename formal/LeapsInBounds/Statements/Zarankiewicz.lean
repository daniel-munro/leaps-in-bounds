module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod

/-!
# Zarankiewicz numbers

Formal statements of bounds on the Zarankiewicz number `Z(m, n, s, t)`: the
maximum number of `1`s (edges) in an `m × n` Boolean matrix (bipartite graph
with parts of size `m` and `n`) that contains no `s × t` all-`1` submatrix
(`K_{s,t}`).

A certificate for `zarankiewicz-k33-{m}-{n}` with lower bound `k` must prove
`LowerBound 3 3 m n k`, and one with upper bound `k` must prove
`UpperBound 3 3 m n k`. Similarly `zarankiewicz-k44-{n}` uses `s = 4, t = 4, m = n`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.Zarankiewicz

/-- `M` contains an `s × t` all-`true` biclique `K_{s,t}`. -/
def HasBiclique (m n s t : ℕ) (M : Fin m → Fin n → Bool) : Prop :=
  ∃ (rs : Finset (Fin m)) (cs : Finset (Fin n)),
    rs.card = s ∧ cs.card = t ∧ ∀ r ∈ rs, ∀ c ∈ cs, M r c = true

/-- Total number of `true` entries in `M`. -/
def edgeCount (m n : ℕ) (M : Fin m → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n => M p.1 p.2 = true).card

/-- `Z(m, n, s, t) ≥ k`: some `m × n` `K_{s,t}`-free matrix has at least `k` `true` entries. -/
def LowerBound (s t m n k : ℕ) : Prop :=
  ∃ M : Fin m → Fin n → Bool, ¬ HasBiclique m n s t M ∧ edgeCount m n M ≥ k

/-- `Z(m, n, s, t) ≤ k`: every `m × n` `K_{s,t}`-free matrix has at most `k` `true` entries. -/
def UpperBound (s t m n k : ℕ) : Prop :=
  ∀ M : Fin m → Fin n → Bool, ¬ HasBiclique m n s t M → edgeCount m n M ≤ k

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {s t m n a b : ℕ} (hl : LowerBound s t m n a)
    (hu : UpperBound s t m n b) : a ≤ b := by
  obtain ⟨M, hfree, hge⟩ := hl
  exact Nat.le_trans hge (hu M hfree)

end LeapsInBounds.Zarankiewicz
