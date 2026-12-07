module

public import LeapsInBounds.Statements.Folding

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingTranspose

open Folding

/-- Relabel the cells by swapping coordinates and keep each height unchanged. -/
def transpose {m n : ℕ} : (Fin m × Fin n ≃ Fin (m * n)) ≃
    (Fin n × Fin m ≃ Fin (n * m)) :=
  Equiv.equivCongr (Equiv.prodComm (Fin m) (Fin n)) (finCongr (Nat.mul_comm m n))

theorem isFolding_transpose {m n : ℕ} (l : Fin m × Fin n ≃ Fin (m*n)) :
    IsFolding (transpose l) ↔ IsFolding l := by
  constructor
  · intro h
    constructor
    · intro a b c d hab hcol hcd hcol' hparity
      exact h.2 a.swap b.swap c.swap d.swap hab hcol hcd hcol' hparity
    · intro a b c d hab hrow hcd hrow' hparity
      exact h.1 a.swap b.swap c.swap d.swap hab hrow hcd hrow' hparity
  · intro h
    constructor
    · intro a b c d hab hcol hcd hcol' hparity
      exact h.2 a.swap b.swap c.swap d.swap hab hcol hcd hcol' hparity
    · intro a b c d hab hrow hcd hrow' hparity
      exact h.1 a.swap b.swap c.swap d.swap hab hrow hcd hrow' hparity

theorem count_transpose (m n : ℕ) : count m n = count n m :=
  Nat.card_congr (transpose.subtypeEquiv (fun l => (isFolding_transpose l).symm))

end LeapsInBounds.Proofs.MapFoldingTranspose
