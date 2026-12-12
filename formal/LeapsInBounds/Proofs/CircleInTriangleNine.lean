module

public import LeapsInBounds.Proofs.CircleInTriangleBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Nine unit disks in an equilateral triangle

The sharp value was established by H. Melissen (1993). Use the three
distances to the sides of the triangle of centers. They sum to its height
3r. Dividing each side into thirds produces nine small triangles. If
r < √3, each holds at most one center. The six small triangles meeting
at the central vertex would then all be occupied. Each adjacency gives
a strict inequality in one of the three coordinates. Summing these six
inequalities gives a contradiction.
-/

namespace LeapsInBounds.Proofs.CircleInTriangleNine
open LeapsInBounds.CircleInTriangle CircleInTriangleBasic

/-- On the zero-sum plane, the largest absolute coordinate controls
the squared norm. Two coordinates always have the same weak sign. -/
private theorem hexagon {x y z r : ℝ} (sum : x+y+z=0)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r) :
    x^2 + y^2 + z^2 ≤ 2*r^2 := by
  have xx := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have yy := sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2
  have zz := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  have same : 0 ≤ x*y ∨ 0 ≤ x*z ∨ 0 ≤ y*z := by
    rcases le_total 0 x with a | a
    · rcases le_total 0 y with b | b
      · exact Or.inl (mul_nonneg a b)
      rcases le_total 0 z with d | d
      · exact Or.inr (Or.inl (mul_nonneg a d))
      · exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos b d))
    · rcases le_total y 0 with b | b
      · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos a b)
      rcases le_total z 0 with d | d
      · exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos a d))
      · exact Or.inr (Or.inr (mul_nonneg b d))
  rcases same with a | a | a
  · have eq : z = -(x+y) := by linarith
    rw [eq] at zz ⊢
    nlinarith
  · have eq : y = -(x+z) := by linarith
    rw [eq] at yy ⊢
    nlinarith
  · have eq : x = -(y+z) := by linarith
    rw [eq] at xx ⊢
    nlinarith

private def interval (r u x : ℝ) : Prop := u ≤ x ∧ x ≤ u + r

/-- The first three labels are inverted triangles. The next three are
their neighbors around the center. The last three are the corners. -/
private def region (r x y z : ℝ) (i : Fin 9) : Prop :=
  interval r (![r,0,0,r,r,0,2*r,0,0] i) x ∧
  interval r (![0,r,0,r,0,r,0,2*r,0] i) y ∧
  interval r (![0,0,r,0,r,r,0,0,2*r] i) z

private theorem covers {r x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (sum : x+y+z=3*r) : ∃ i : Fin 9, region r x y z i := by
  by_cases a : 2*r ≤ x
  · exact ⟨6,by norm_num [region,interval]; repeat' first | constructor | linarith⟩
  by_cases b : 2*r ≤ y
  · exact ⟨7,by norm_num [region,interval]; repeat' first | constructor | linarith⟩
  by_cases c : 2*r ≤ z
  · exact ⟨8,by norm_num [region,interval]; repeat' first | constructor | linarith⟩
  by_cases u : r ≤ x
  · by_cases v : r ≤ y
    · exact ⟨3,by norm_num [region,interval]; repeat' first | constructor | linarith⟩
    by_cases w : r ≤ z
    · exact ⟨4,by norm_num [region,interval]; repeat' first | constructor | linarith⟩
    exact ⟨0,by norm_num [region,interval]; repeat' first | constructor | linarith⟩
  by_cases v : r ≤ y
  · by_cases w : r ≤ z
    · exact ⟨5,by norm_num [region,interval]; repeat' first | constructor | linarith⟩
    exact ⟨1,by norm_num [region,interval]; repeat' first | constructor | linarith⟩
  exact ⟨2,by norm_num [region,interval]; repeat' first | constructor | linarith⟩

private theorem narrow {r u x y : ℝ} (hx : interval r u x) (hy : interval r u y) :
    |x-y| ≤ r := by
  unfold interval at hx hy
  rw [abs_le]
  constructor <;> linarith

private theorem six {r : ℝ} (x y z : Fin 9 → ℝ)
    (sum : ∀ i, x i + y i + z i = 3*r)
    (box : ∀ i, region r (x i) (y i) (z i) i)
    (apart : ∀ i j, i ≠ j → |x i-x j| ≤ r → |y i-y j| ≤ r → |z i-z j| ≤ r → False) :
    False := by
  have a := box 0
  have b := box 1
  have c := box 2
  have d := box 3
  have e := box 4
  have f := box 5
  norm_num [region,interval] at a b c d e f
  have s₁ : y 0 + r < y 3 := by
    by_contra! h
    apply apart 0 3 (by decide) <;> rw [abs_le] <;> constructor <;> linarith only [a,d,h]
  have s₂ : z 0 + r < z 4 := by
    by_contra! h
    apply apart 0 4 (by decide) <;> rw [abs_le] <;> constructor <;> linarith only [a,e,h]
  have s₃ : x 1 + r < x 3 := by
    by_contra! h
    apply apart 1 3 (by decide) <;> rw [abs_le] <;> constructor <;> linarith only [b,d,h]
  have s₄ : z 1 + r < z 5 := by
    by_contra! h
    apply apart 1 5 (by decide) <;> rw [abs_le] <;> constructor <;> linarith only [b,f,h]
  have s₅ : x 2 + r < x 4 := by
    by_contra! h
    apply apart 2 4 (by decide) <;> rw [abs_le] <;> constructor <;> linarith only [c,e,h]
  have s₆ : y 2 + r < y 5 := by
    by_contra! h
    apply apart 2 5 (by decide) <;> rw [abs_le] <;> constructor <;> linarith only [c,f,h]
  linarith [sum 0,sum 1,sum 2,sum 3,sum 4,sum 5]

public theorem lower : RadicalLowerBound 9 [(6,1),(2,3)] 1 := by
  intro s p pack
  norm_num [radical]
  suffices hh : √3 * 3 ≤ h s by linarith [le_side hh]
  by_contra! hs
  let r := h s / 3
  have sum (i : Fin 9) : a (p i) + b (p i) + c s (p i) = 3*r := by
    rw [a_add_b_add_c]
    unfold r
    ring
  have nn (i : Fin 9) := nonneg (pack.2.1 i)
  have hr : r^2 < 3 := by
    have pos : 0 ≤ r := by linarith [sum 0, nn 0]
    have lt : r < √3 := by unfold r; linarith
    nlinarith [sqrt3_mul_self, sqrt3_pos]
  have apart (i j : Fin 9) (ne : i ≠ j)
      (u : |a (p i)-a (p j)| ≤ r) (v : |b (p i)-b (p j)| ≤ r)
      (w : |c s (p i)-c s (p j)| ≤ r) : False := by
    have bad := hexagon (by linarith [sum i,sum j]) u v w
    have good := four_le_dist_sq pack ne
    rw [dist_sq s] at good
    linarith
  have occ (i : Fin 9) : ∃ j, region r (a (p i)) (b (p i)) (c s (p i)) j :=
    covers (nn i).1 (nn i).2.1 (nn i).2.2 (sum i)
  choose labels hl using occ
  have inj : Function.Injective labels := by
    intro i j eq
    by_contra ne
    have hi := hl i
    rw [eq] at hi
    have hj := hl j
    exact apart i j ne (narrow hi.1 hj.1) (narrow hi.2.1 hj.2.1) (narrow hi.2.2 hj.2.2)
  choose rep hrep using Finite.surjective_of_injective inj
  refine six (r := r) (fun i => a (p (rep i))) (fun i => b (p (rep i)))
    (fun i => c s (p (rep i))) (fun i => sum (rep i)) ?_ ?_
  · intro i
    have chosen := hl (rep i)
    rwa [hrep] at chosen
  · intro i j ne
    exact apart _ _ (fun eq => ne (by rw [← hrep i,eq,hrep]))

end LeapsInBounds.Proofs.CircleInTriangleNine
