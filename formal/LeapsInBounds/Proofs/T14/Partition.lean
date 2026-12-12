module

public import LeapsInBounds.Proofs.T14.Coordinates

namespace LeapsInBounds.Proofs.T14

private theorem box_of_bounds {r : ℝ} {p : Point} (i : Fin 16) (a b c : ℕ)
    (corner : base i = ![a,b,c])
    (h₀ : (a : ℝ)*r ≤ p 0 ∧ p 0 ≤ (a : ℝ)*r + r)
    (h₁ : (b : ℝ)*r ≤ p 1 ∧ p 1 ≤ (b : ℝ)*r + r)
    (h₂ : (c : ℝ)*r ≤ p 2 ∧ p 2 ≤ (c : ℝ)*r + r) : InBox r i p := by
  intro t
  rw [corner]
  fin_cases t
  · exact h₀
  · exact h₁
  · exact h₂

/-- Slice by the first coordinate, then by the other two. The total
coordinate sum supplies the opposite bound on each remaining interval. -/
public theorem partition {r : ℝ} (p : Point) (_hr : 0 ≤ r)
    (hn : ∀ t, 0 ≤ p t) (ht : Total r p) : ∃ i : Fin 16, InBox r i p := by
  have h₀ := hn 0
  have h₁ := hn 1
  have h₂ := hn 2
  change p 0 + p 1 + p 2 = 4*r at ht
  by_cases x₃ : 3*r ≤ p 0
  · refine ⟨9, box_of_bounds 9 3 0 0 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
  by_cases x₂ : 2*r ≤ p 0
  · by_cases y₁ : r ≤ p 1
    · refine ⟨8, box_of_bounds 8 2 1 0 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
    by_cases z₁ : r ≤ p 2
    · refine ⟨7, box_of_bounds 7 2 0 1 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
    refine ⟨15, box_of_bounds 15 2 0 0 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
  by_cases x₁ : r ≤ p 0
  · by_cases y₂ : 2*r ≤ p 1
    · refine ⟨6, box_of_bounds 6 1 2 0 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
    by_cases z₂ : 2*r ≤ p 2
    · refine ⟨4, box_of_bounds 4 1 0 2 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
    by_cases y₁ : r ≤ p 1
    · by_cases z₁ : r ≤ p 2
      · refine ⟨5, box_of_bounds 5 1 1 1 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
      refine ⟨14, box_of_bounds 14 1 1 0 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
    refine ⟨13, box_of_bounds 13 1 0 1 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
  by_cases y₃ : 3*r ≤ p 1
  · refine ⟨3, box_of_bounds 3 0 3 0 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
  by_cases z₃ : 3*r ≤ p 2
  · refine ⟨0, box_of_bounds 0 0 0 3 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
  by_cases y₂ : 2*r ≤ p 1
  · by_cases z₁ : r ≤ p 2
    · refine ⟨2, box_of_bounds 2 0 2 1 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
    refine ⟨12, box_of_bounds 12 0 2 0 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
  by_cases z₂ : 2*r ≤ p 2
  · by_cases y₁ : r ≤ p 1
    · refine ⟨1, box_of_bounds 1 0 1 2 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
    refine ⟨10, box_of_bounds 10 0 0 2 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith
  refine ⟨11, box_of_bounds 11 0 1 1 rfl ?_ ?_ ?_⟩ <;> constructor <;> norm_num <;> linarith

end LeapsInBounds.Proofs.T14
