module

public import LeapsInBounds.Proofs.ZEdgeCaps

@[expose] public section
namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000


/-- The deletion inequality extends a square bound to all larger rectangles. -/
private theorem grow_line {q : ℤ} {b r : ℕ} (hb : 0 < b)
    (h : Cap 4 b r (((b:ℤ)-4)*((r:ℤ)-4)+q))
    (step : q < (b:ℤ) + 4*((r:ℤ)-4)) (a : ℕ) (ha : b ≤ a) :
    Cap 4 a r (((a:ℤ)-4)*((r:ℤ)-4)+q) := by
  induction a,ha using Nat.le_induction with
  | base => exact h
  | succ a ha ih =>
    apply grow ih (by omega)
    push_cast
    have h' : q < (a:ℤ)+4*((r:ℤ)-4) := by omega
    linarith

private theorem line11 (z : UpperBound 11 4 86) (a : ℕ) (ha : 11 ≤ a) :
    Cap 4 a 11 (((a:ℤ)-4)*((11:ℤ)-4)+37) :=
  grow_line (b:=11) (by decide) (square_cap z) (by decide) _ ha

private theorem rect12 (z : UpperBound 12 4 100) (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) :
    Cap 4 a b (((a:ℤ)-4)*((b:ℤ)-4)+36) := by
  have w : Cap 4 b 12 (((b:ℤ)-4)*((12:ℤ)-4)+36) :=
    grow_line (b:=12) (by decide) (square_cap z) (by decide) _ hb
  have v : Cap 4 12 b (((12:ℤ)-4)*((b:ℤ)-4)+36) := by
    rw [mul_comm]
    exact cap_flip w
  intro N M A B
  exact grow_line (b:=12) (r:=b) (q:=36) (by decide) v (by omega) _ ha M A B

def allowance (a b : ℕ) : ℤ :=
  ((a:ℤ)-4)*((b:ℤ)-4)+36+(if a=11 ∨ b=11 then 1 else 0)

theorem rect (z11 : UpperBound 11 4 86) (z12 : UpperBound 12 4 100)
    (a b : ℕ) (ha : 11 ≤ a) (hb : 11 ≤ b) : Cap 4 a b (allowance a b) := by
  unfold allowance
  by_cases h : b=11
  · subst b
    rw [ite_eq_left (Or.inr rfl), add_assoc]
    exact line11 z11 a ha
  by_cases j : a=11
  · subst a
    rw [ite_eq_left (Or.inl rfl), add_assoc, mul_comm]
    exact cap_flip (line11 z11 b hb)
  rw [ite_eq_right (by omega),add_zero]
  exact rect12 z12 a b (by omega) (by omega)

abbrev Large := Board 18
abbrev I := Fin 18
abbrev F := Finset I

theorem min_degree (z : UpperBound 17 5 213) (M : Large) (cl : clear M 5 univ univ)
    (big : 237 ≤ ones M) (i : I) : 12 ≤ deg M i := by
  have cap : Cap 5 17 18 225 :=
    cap_flip (grow (r:=17) (square_cap z) (by decide) (by decide))
  have q := cap M (univ.erase i) univ (by simp) (by simp) (clear_smaller cl (erase_subset _ _) (Subset.refl _))
  rw [row_erase _ _ _ _ (mem_univ _),← count_mass, Finset.sum_boole] at q
  change (ones M:ℤ) - (deg M i:ℤ) ≤ (225:ℤ) at q
  omega

end LeapsInBounds.Proofs.EdgeNeighborhood
