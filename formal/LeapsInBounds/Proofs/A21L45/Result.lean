import LeapsInBounds.Proofs.A21L45.Lift
import LeapsInBounds.Proofs.A21L45.Force2
import LeapsInBounds.Proofs.A21L45.Force3

namespace A21L45
open LeapsInBounds.BinaryCode

theorem necessary {x : Code} (g : Good x) : Pattern2 ∨ Pattern3 := by
  by_contra bad
  apply contradiction g (caps g) _ (farFacts g)
  refine ⟨?_,?_,fun _ _ _ => uniqueBranch2 g⟩
  · intro i j e hi ci
    refine ⟨noBranch3 g e hi ci,?_⟩
    intro hj; by_contra wrong
    exact bad (.inr (force3 g e hi hj ci (by omega)))
  · intro i j e hi ci hj; by_contra wrong
    exact bad (.inl (force2 g e hi hj ci (by omega)))

/-- Unconditional: a counterexample forces one of two exact 13-row distance matrices. -/
theorem reduction : ¬ UpperBound 21 10 45 → Pattern2 ∨ Pattern3 := by
  intro bad
  obtain ⟨x,g⟩ := normalize bad
  exact necessary g

/-- Conditional only. Neither exclusion is imported or postulated. -/
theorem upper45_of_exclusions (h2 : ¬ Pattern2) (h3 : ¬ Pattern3) : UpperBound 21 10 45 := by
  by_contra bad
  exact (reduction bad).elim h2 h3

set_option maxRecDepth 4096
theorem refine2 (hp : Pattern2) : Lift2 0 ∨ Lift2 1 := by
  obtain ⟨i, j, k, l, u, a0, a1, b0, b1, b2, b3, b4, b5, hi_j, hi_k, hi_l, hj_u, hi_a0, hi_a1, hj_b0, hj_b1, hj_b2, hj_b3, hj_b4, hj_b5, hi_u, hi_b0, hi_b1, hi_b2, hi_b3, hi_b4, hi_b5, hj_k, hj_l, hj_a0, hj_a1, hk_l, hk_u, hk_a0, hk_a1, hk_b0, hk_b1, hk_b2, hk_b3, hk_b4, hk_b5, hl_u, hl_a0, hl_a1, hl_b0, hl_b1, hl_b2, hl_b3, hl_b4, hl_b5, hu_a0, hu_a1, hu_b0, hu_b1, hu_b2, hu_b3, hu_b4, hu_b5, ha0_a1, ha0_b0, ha0_b1, ha0_b2, ha0_b3, ha0_b4, ha0_b5, ha1_b0, ha1_b1, ha1_b2, ha1_b3, ha1_b4, ha1_b5, hb0_b1, hb0_b2, hb0_b3, hb0_b4, hb0_b5, hb1_b2, hb1_b3, hb1_b4, hb1_b5, hb2_b3, hb2_b4, hb2_b5, hb3_b4, hb3_b5, hb4_b5, _⟩ := hp
  have h := counts2 i j k l u a0 a1 b0 b1 b2 b3 b4 b5 hi_j hi_k hi_l hj_u hi_a0 hi_a1 hj_b0 hj_b1 hj_b2 hj_b3 hj_b4 hj_b5 hi_u hi_b0 hi_b1 hi_b2 hi_b3 hi_b4 hi_b5 hj_k hj_l hj_a0 hj_a1 hk_l hk_u hk_a0 hk_a1 hk_b0 hk_b1 hk_b2 hk_b3 hk_b4 hk_b5 hl_u hl_a0 hl_a1 hl_b0 hl_b1 hl_b2 hl_b3 hl_b4 hl_b5 hu_a0 hu_a1 hu_b0 hu_b1 hu_b2 hu_b3 hu_b4 hu_b5 ha0_a1 ha0_b0 ha0_b1 ha0_b2 ha0_b3 ha0_b4 ha0_b5 ha1_b0 ha1_b1 ha1_b2 ha1_b3 ha1_b4 ha1_b5 hb0_b1 hb0_b2 hb0_b3 hb0_b4 hb0_b5 hb1_b2 hb1_b3 hb1_b4 hb1_b5 hb2_b3 hb2_b4 hb2_b5 hb3_b4 hb3_b5 hb4_b5
  rcases hist2 h with h0|h1
  · left; exact ⟨i, j, k, l, u, a0, a1, b0, b1, b2, b3, b4, b5, hi_j, hi_k, hi_l, hj_u, hi_a0, hi_a1, hj_b0, hj_b1, hj_b2, hj_b3, hj_b4, hj_b5, hi_u, hi_b0, hi_b1, hi_b2, hi_b3, hi_b4, hi_b5, hj_k, hj_l, hj_a0, hj_a1, hk_l, hk_u, hk_a0, hk_a1, hk_b0, hk_b1, hk_b2, hk_b3, hk_b4, hk_b5, hl_u, hl_a0, hl_a1, hl_b0, hl_b1, hl_b2, hl_b3, hl_b4, hl_b5, hu_a0, hu_a1, hu_b0, hu_b1, hu_b2, hu_b3, hu_b4, hu_b5, ha0_a1, ha0_b0, ha0_b1, ha0_b2, ha0_b3, ha0_b4, ha0_b5, ha1_b0, ha1_b1, ha1_b2, ha1_b3, ha1_b4, ha1_b5, hb0_b1, hb0_b2, hb0_b3, hb0_b4, hb0_b5, hb1_b2, hb1_b3, hb1_b4, hb1_b5, hb2_b3, hb2_b4, hb2_b5, hb3_b4, hb3_b5, hb4_b5, h0⟩
  · right; exact ⟨i, j, k, l, u, a0, a1, b0, b1, b2, b3, b4, b5, hi_j, hi_k, hi_l, hj_u, hi_a0, hi_a1, hj_b0, hj_b1, hj_b2, hj_b3, hj_b4, hj_b5, hi_u, hi_b0, hi_b1, hi_b2, hi_b3, hi_b4, hi_b5, hj_k, hj_l, hj_a0, hj_a1, hk_l, hk_u, hk_a0, hk_a1, hk_b0, hk_b1, hk_b2, hk_b3, hk_b4, hk_b5, hl_u, hl_a0, hl_a1, hl_b0, hl_b1, hl_b2, hl_b3, hl_b4, hl_b5, hu_a0, hu_a1, hu_b0, hu_b1, hu_b2, hu_b3, hu_b4, hu_b5, ha0_a1, ha0_b0, ha0_b1, ha0_b2, ha0_b3, ha0_b4, ha0_b5, ha1_b0, ha1_b1, ha1_b2, ha1_b3, ha1_b4, ha1_b5, hb0_b1, hb0_b2, hb0_b3, hb0_b4, hb0_b5, hb1_b2, hb1_b3, hb1_b4, hb1_b5, hb2_b3, hb2_b4, hb2_b5, hb3_b4, hb3_b5, hb4_b5, h1⟩

theorem refine3 (hp : Pattern3) : Lift3 0 ∨ Lift3 1 := by
  obtain ⟨i, j, k, l, u, a0, a1, a2, b0, b1, b2, b3, b4, hi_j, hi_k, hi_l, hj_u, hi_a0, hi_a1, hi_a2, hj_b0, hj_b1, hj_b2, hj_b3, hj_b4, hi_u, hi_b0, hi_b1, hi_b2, hi_b3, hi_b4, hj_k, hj_l, hj_a0, hj_a1, hj_a2, hk_l, hk_u, hk_a0, hk_a1, hk_a2, hk_b0, hk_b1, hk_b2, hk_b3, hk_b4, hl_u, hl_a0, hl_a1, hl_a2, hl_b0, hl_b1, hl_b2, hl_b3, hl_b4, hu_a0, hu_a1, hu_a2, hu_b0, hu_b1, hu_b2, hu_b3, hu_b4, ha0_a1, ha0_a2, ha0_b0, ha0_b1, ha0_b2, ha0_b3, ha0_b4, ha1_a2, ha1_b0, ha1_b1, ha1_b2, ha1_b3, ha1_b4, ha2_b0, ha2_b1, ha2_b2, ha2_b3, ha2_b4, hb0_b1, hb0_b2, hb0_b3, hb0_b4, hb1_b2, hb1_b3, hb1_b4, hb2_b3, hb2_b4, hb3_b4, _⟩ := hp
  have h := counts3 i j k l u a0 a1 a2 b0 b1 b2 b3 b4 hi_j hi_k hi_l hj_u hi_a0 hi_a1 hi_a2 hj_b0 hj_b1 hj_b2 hj_b3 hj_b4 hi_u hi_b0 hi_b1 hi_b2 hi_b3 hi_b4 hj_k hj_l hj_a0 hj_a1 hj_a2 hk_l hk_u hk_a0 hk_a1 hk_a2 hk_b0 hk_b1 hk_b2 hk_b3 hk_b4 hl_u hl_a0 hl_a1 hl_a2 hl_b0 hl_b1 hl_b2 hl_b3 hl_b4 hu_a0 hu_a1 hu_a2 hu_b0 hu_b1 hu_b2 hu_b3 hu_b4 ha0_a1 ha0_a2 ha0_b0 ha0_b1 ha0_b2 ha0_b3 ha0_b4 ha1_a2 ha1_b0 ha1_b1 ha1_b2 ha1_b3 ha1_b4 ha2_b0 ha2_b1 ha2_b2 ha2_b3 ha2_b4 hb0_b1 hb0_b2 hb0_b3 hb0_b4 hb1_b2 hb1_b3 hb1_b4 hb2_b3 hb2_b4 hb3_b4
  rcases hist3 h with h0|h1
  · left; exact ⟨i, j, k, l, u, a0, a1, a2, b0, b1, b2, b3, b4, hi_j, hi_k, hi_l, hj_u, hi_a0, hi_a1, hi_a2, hj_b0, hj_b1, hj_b2, hj_b3, hj_b4, hi_u, hi_b0, hi_b1, hi_b2, hi_b3, hi_b4, hj_k, hj_l, hj_a0, hj_a1, hj_a2, hk_l, hk_u, hk_a0, hk_a1, hk_a2, hk_b0, hk_b1, hk_b2, hk_b3, hk_b4, hl_u, hl_a0, hl_a1, hl_a2, hl_b0, hl_b1, hl_b2, hl_b3, hl_b4, hu_a0, hu_a1, hu_a2, hu_b0, hu_b1, hu_b2, hu_b3, hu_b4, ha0_a1, ha0_a2, ha0_b0, ha0_b1, ha0_b2, ha0_b3, ha0_b4, ha1_a2, ha1_b0, ha1_b1, ha1_b2, ha1_b3, ha1_b4, ha2_b0, ha2_b1, ha2_b2, ha2_b3, ha2_b4, hb0_b1, hb0_b2, hb0_b3, hb0_b4, hb1_b2, hb1_b3, hb1_b4, hb2_b3, hb2_b4, hb3_b4, h0⟩
  · right; exact ⟨i, j, k, l, u, a0, a1, a2, b0, b1, b2, b3, b4, hi_j, hi_k, hi_l, hj_u, hi_a0, hi_a1, hi_a2, hj_b0, hj_b1, hj_b2, hj_b3, hj_b4, hi_u, hi_b0, hi_b1, hi_b2, hi_b3, hi_b4, hj_k, hj_l, hj_a0, hj_a1, hj_a2, hk_l, hk_u, hk_a0, hk_a1, hk_a2, hk_b0, hk_b1, hk_b2, hk_b3, hk_b4, hl_u, hl_a0, hl_a1, hl_a2, hl_b0, hl_b1, hl_b2, hl_b3, hl_b4, hu_a0, hu_a1, hu_a2, hu_b0, hu_b1, hu_b2, hu_b3, hu_b4, ha0_a1, ha0_a2, ha0_b0, ha0_b1, ha0_b2, ha0_b3, ha0_b4, ha1_a2, ha1_b0, ha1_b1, ha1_b2, ha1_b3, ha1_b4, ha2_b0, ha2_b1, ha2_b2, ha2_b3, ha2_b4, hb0_b1, hb0_b2, hb0_b3, hb0_b4, hb1_b2, hb1_b3, hb1_b4, hb2_b3, hb2_b4, hb3_b4, h1⟩

theorem four_cases (bad : ¬ UpperBound 21 10 45) : Four := by
  rcases reduction bad with h|h
  · rcases refine2 h with u|u
    · exact .inl u
    · exact .inr (.inl u)
  · exact .inr (.inr (refine3 h))

theorem upper45_of_four (a : ¬ Lift2 0) (b : ¬ Lift2 1) (c : ¬ Lift3 0) (d : ¬ Lift3 1) :
    UpperBound 21 10 45 := by
  by_contra bad
  rcases four_cases bad with u|u|u|u
  · exact a u
  · exact b u
  · exact c u
  · exact d u
end A21L45
