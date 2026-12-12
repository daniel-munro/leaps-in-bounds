module

public import LeapsInBounds.Proofs.T14.Coordinates
import LeapsInBounds.Proofs.CircleInTriangleNine

namespace LeapsInBounds.Proofs.T14
open LeapsInBounds.CircleInTriangle LeapsInBounds.Proofs.CircleInTriangleBasic

public theorem parameters {s : ℝ} {p : Fin 14 → LeapsInBounds.CircleInTriangle.Plane}
    (pack : LeapsInBounds.CircleInTriangle.IsPacking s p) (short : s < 8 + 2 * √3) :
    ∃ (r : ℝ) (q : Fin 14 → Point), 0 ≤ r ∧ (∀ i t, 0 ≤ q i t) ∧
      (∀ i, Total r (q i)) ∧ ∀ i j, i ≠ j → Far r (q i) (q j) := by
  let r := h s / 4
  let q (i : Fin 14) : Point := ![a (p i), b (p i), c s (p i)]
  have sum (i : Fin 14) : a (p i) + b (p i) + c s (p i) = 4*r := by
    rw [a_add_b_add_c]
    dsimp [r]; ring
  have nn (i : Fin 14) := nonneg (pack.2.1 i)
  have pos : 0 ≤ r := by
    obtain ⟨ha,hb,hc⟩ := nn 0
    linarith only [sum 0,ha,hb,hc]
  have lt : r < √3 := by
    by_contra! hle
    have height : √3 * 4 ≤ h s := by dsimp [r] at hle; linarith only [hle]
    linarith only [le_side height,short]
  have small : r^2 < 3 := by
    nlinarith only [mul_pos (sub_pos.mpr lt) (add_pos_of_pos_of_nonneg sqrt3_pos pos),
      sqrt3_mul_self]
  refine ⟨r,q,pos,?_,?_,?_⟩
  · intro i t
    obtain ⟨ha,hb,hc⟩ := nn i
    fin_cases t <;> first | exact ha | exact hb | exact hc
  · intro i
    exact sum i
  · intro i j ij
    by_contra nope
    have narrow (t : Fin 3) : |q i t - q j t| ≤ r := by
      have forward : q i t - q j t ≤ r :=
        le_of_not_gt (fun e => nope ⟨t,Or.inl e⟩)
      have reverse : q j t - q i t ≤ r :=
        le_of_not_gt (fun e => nope ⟨t,Or.inr e⟩)
      exact abs_le.mpr ⟨by linarith only [reverse],forward⟩
    have zero : (a (p i)-a (p j)) + (b (p i)-b (p j)) + (c s (p i)-c s (p j)) = 0 := by
      linarith only [sum i,sum j]
    have upper := LeapsInBounds.Proofs.CircleInTriangleNine.hexagon zero
      (narrow 0) (narrow 1) (narrow 2)
    have lower := four_le_dist_sq pack ij
    rw [dist_sq s] at lower
    linarith only [upper,lower,small]

end LeapsInBounds.Proofs.T14
