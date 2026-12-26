module
public import LeapsInBounds.Proofs.BandDisjoint
public import LeapsInBounds.Proofs.MapFoldingTranspose

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingTranspose

/-- Rooted folding count on the positive dimensions (m+1) × (n+1). -/
noncomputable def H (m n : ℕ) : ℕ := Nat.card (Rooted (origin m n))

theorem count_H (m n : ℕ) : count (m+1) (n+1)=(m+1)*(n+1)*H m n :=
  count_rooted (origin m n)

theorem H_exact_of_count (m n v : ℕ)
    (h : count (m+1) (n+1)=(m+1)*(n+1)*v) : H m n=v := by
  rw [count_H] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) h

theorem H_transpose (m n : ℕ) : H m n=H n m := by
  have h := count_transpose (m+1) (n+1)
  rw [count_H,count_H] at h
  rw [Nat.mul_comm (n+1) (m+1)] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) h

theorem H_one_end (m n p : ℕ) (h : 0<n) :
    H m n * H 0 (p+1) ≤ H m (n+p) := count_rooted_band m n p h

/-- Both-end inequality in conventional dimensions:
    twice the base root count times the strip-root multiplier is at most
    the fine count plus middle count times the squared multiplier. -/
theorem H_disjoint (m n p : ℕ) (h : p+2≤n) :
    2*(H m n*H 0 (p+1)) ≤ H m (n+p)+ H m (n-p)*(H 0 (p+1)*H 0 (p+1)) := by
  have hb := rooted_two_end_lower m n p h
  rw [rooted_card_eq (ar m n p h) (origin m n),
    rooted_card_eq (af m n p h) (origin m (n+p)),
    rooted_card_eq (ai m n p h) (origin m (n-p))] at hb
  exact hb

/-- An exact pattern count permits subtraction of the intersection upper
    bound when turning the union inequality into a numerical lower bound. -/
theorem H_two_from (m n p L U R T : ℕ) (h : p+2≤n)
    (hl : L≤H m n) (hu : H m (n-p)≤U) (hr : H 0 (p+1)=R)
    (hnum : T+U*(R*R)≤2*(L*R)) :
    T≤H m (n+p) := by
  have hb := H_disjoint m n p h
  rw [hr] at hb
  have h1 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right R hl)
  have h2 := Nat.mul_le_mul_right (R*R) hu
  have h3 := hnum.trans (h1.trans (hb.trans (Nat.add_le_add_left h2 _)))
  omega

theorem H_one_from (m n p L R T : ℕ) (h : 0<n)
    (hl : L≤H m n) (hr : R≤H 0 (p+1)) (hnum : T≤L*R) :
    T≤H m (n+p) :=
  hnum.trans ((Nat.mul_le_mul hl hr).trans (H_one_end m n p h))

theorem lower_from_H (m n L T : ℕ) (h : L≤H m n)
    (hnum : T≤(m+1)*(n+1)*L) : LowerBound (m+1) (n+1) T := by
  unfold LowerBound
  rw [count_H]
  exact hnum.trans (Nat.mul_le_mul_left _ h)

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
