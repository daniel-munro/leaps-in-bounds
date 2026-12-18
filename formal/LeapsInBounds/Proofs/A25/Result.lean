import LeapsInBounds.Proofs.A25.Local

namespace A25
open LeapsInBounds.BinaryCode

/-- Exact reduction at the 54-word target. This is not an upper bound. -/
theorem upper54_of_excluded (h : ¬ ∃ x : Code 54, Good x) :
    UpperBound 25 12 53 := by
  by_contra bad
  obtain ⟨x,g⟩ := normalize54 bad
  exact h ⟨x,g⟩

/-- Exact reduction at the 55-word target. This is not an upper bound. -/
theorem upper55_of_excluded (h : ¬ ∃ x : Code 55, Good x) :
    UpperBound 25 12 54 := by
  by_contra bad
  obtain ⟨x,g⟩ := normalize55 bad
  exact h ⟨x,g⟩

theorem necessary54 {x : Code 54} (g : Good x) :
    (A x + B x = 16*N x 16 + 48*N x 18 + 96*N x 20 + 160*N x 22 + 240*N x 24 - 13932) ∧
      576 ≤ B x ∧ 800 ≤ B x + 5*A x :=
  ⟨sumAB54 g, columns54 g⟩

theorem necessary55 {x : Code 55} (g : Good x) :
    (A x + B x = 16*N x 16 + 48*N x 18 + 96*N x 20 + 160*N x 22 + 240*N x 24 - 14795) ∧
      300 ≤ B x ∧ 425 ≤ B x + 5*A x :=
  ⟨sumAB55 g, columns55 g⟩

end A25
