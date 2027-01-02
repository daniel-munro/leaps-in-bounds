import LeapsInBounds.Proofs.ZTrim

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

/- Integer multipliers for the local four-cycle inequalities on 17 by 18.
   The two endpoint charges pay at least 9,999,979 for every edge. -/
structure Coeff where
  t : ℤ
  p : ℤ
  q : ℤ

def leftW : ℕ → Coeff
  | 11 => ⟨8,36270,-262392⟩
  | 12 => ⟨8,47187,-1288558⟩
  | 13 => ⟨9,46612,-2171119⟩
  | 14 => ⟨10,50808,-3608954⟩
  | 15 => ⟨10,61084,-4574074⟩
  | 16 => ⟨11,59722,-5452258⟩
  | 17 => ⟨12,58193,-6256059⟩
  | 18 => ⟨12,64624,-6800265⟩
  | _ => ⟨0,0,0⟩

def rightW : ℕ → Coeff
  | 12 => ⟨8,26126,4690385⟩
  | 13 => ⟨9,13584,5190717⟩
  | 14 => ⟨9,5045,5753143⟩
  | 15 => ⟨10,0,5884190⟩
  | 16 => ⟨11,0,5516428⟩
  | 17 => ⟨12,0,5191932⟩
  | _ => ⟨0,0,0⟩

def price (w : Coeff) (d e : ℕ) := w.q + w.p*(2*w.t*((e:ℤ)-1) - wide d e)
def budgetW (w : Coeff) (d : ℕ) (n : ℤ) := (d:ℤ)*w.q + w.p*(n*(w.t*(w.t+1)))

theorem left_cap {d : ℕ} (p : 11 ≤ d) (r : d ≤ 18) :
    0 ≤ (leftW d).p ∧ budgetW (leftW d) d 16 ≤ 38896736 := by
  interval_cases d <;> decide +kernel

theorem right_cap {e : ℕ} (p : 12 ≤ e) (r : e ≤ 17) :
    0 ≤ (rightW e).p ∧ budgetW (rightW e) e 17 ≤ 88262852 := by
  interval_cases e <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem per_edge {d e : ℕ} (p : 11 ≤ d) (r : d ≤ 18) (q : 12 ≤ e) (s : e ≤ 17) :
    9999979 ≤ price (leftW d) d e + price (rightW e) e d := by
  interval_cases d <;> interval_cases e <;> decide +kernel

theorem budget_at (cl : clear M 5 univ univ)
    (hi : 11 ≤ deg M i) (hj : ∀ j ∈ adj M i, 11 ≤ deg (flipBoard M) j)
    (gt : ∀ j ∈ adj M i, 12 ≤ deg M i ∨ 12 ≤ deg (flipBoard M) j)
    (w : Coeff) (h : 0 ≤ w.p) (n : ℤ)
    (b : 2*w.t*(∑ x ∈ rest i, common M i x) - n*(w.t*(w.t+1)) ≤
      ∑ j ∈ adj M i, corners M i j) :
    ∑ j ∈ adj M i, price w (deg M i) (deg (flipBoard M) j) ≤ budgetW w (deg M i) n := by
  have z := b.trans (sum_le_sum (s := adj M i) (fun j m => clipped_bound cl m hi (hj j m) (gt j m)))
  rw [touch_sum] at z
  unfold price budgetW
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,← mul_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) h) _

def fee (f : ℕ → Coeff) (M : Large) (i j : I) :=
  price (f (deg M i)) (deg M i) (deg (flipBoard M) j)

theorem reverse_sum (f : I → I → ℤ) (M : Large) :
    ∑ i, ∑ j ∈ adj M i, f i j = ∑ j, ∑ i ∈ adj (flipBoard M) j, f i j := by
  simp only [adj,flipBoard,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => (sum_filter (fun i => M i j = true) (fun i => f i j)).symm)

theorem deg_max (M : Large) (i : I) : deg M i ≤ 18 :=
  (card_le_univ (adj M i)).trans (by simp)

theorem trimmed_contra (cl : clear M 5 univ univ)
    (empty : ∀ j, M z j = false)
    (hi : ∀ i ∈ rest z, 11 ≤ deg M i) (hj : ∀ j, 12 ≤ deg (flipBoard M) j)
    (big : 225 ≤ ones M) : False := by
  have se : adj M z = ∅ := by ext; simp [mem_adj,empty]
  have ne : ∀ j, deg (flipBoard M) j ≤ 17 := by
    intro j
    have h : adj (flipBoard M) j ⊆ rest z := by
      intro i m
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      simp [mem_adj,flipBoard,empty] at m
    exact (card_le_card h).trans_eq (rest_card z)
  have mem : ∀ i j, j ∈ adj M i → i ∈ rest z := by
    intro i j e
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    simp [se] at e
  have left : ∀ i ∈ rest z, ∑ j ∈ adj M i, fee leftW M i j ≤ 38896736 := by
    intro i a
    obtain ⟨p,q⟩ := left_cap (hi i a) (deg_max M i)
    exact le_trans (budget_at cl (hi i a) (fun j _ => (hj j).trans' (by decide))
      (fun j _ => Or.inr (hj j)) _ p 16 (trim_lower z empty i (mem_erase.mp a).1 _)) q
  have right : ∀ j ∈ (univ:F), ∑ i ∈ adj (flipBoard M) j, fee rightW (flipBoard M) j i ≤ 88262852 := by
    intro j _
    obtain ⟨p,q⟩ := right_cap (hj j) (ne j)
    have g : ∀ i ∈ adj (flipBoard M) j, 11 ≤ deg M i := by
      intro i a
      exact hi i (mem _ j (by simpa [mem_adj,flipBoard] using a))
    exact le_trans (budget_at (clear_flip cl) (i := j) (by have := hj j; omega) g
      (fun _ _ => Or.inl (hj j)) _ p 17 (corner_lower _ _ _)) q
  have pay : ∀ i ∈ (univ:F), 9999979 * (deg M i:ℤ) ≤
      ∑ j ∈ adj M i, (fee leftW M i j + fee rightW (flipBoard M) j i) := by
    intro i _
    have p := sum_le_sum (s := adj M i) (fun j h =>
      per_edge (hi i (mem i j h)) (deg_max M i) (hj j) (ne j))
    rw [sum_const,nsmul_eq_mul,mul_comm] at p
    exact p
  have u := sum_le_sum left
  have v := sum_le_sum right
  have w := sum_le_sum pay
  rw [sum_const,nsmul_eq_mul,rest_card] at u
  rw [sum_const,nsmul_eq_mul,show (univ : F).card = 18 by simp] at v
  simp only [sum_add_distrib] at w
  rw [← mul_sum,degrees,reverse_sum (fun i j => fee rightW (flipBoard M) j i) M] at w
  rw [← sum_erase_add univ (fun i => ∑ j ∈ adj M i, fee leftW M i j) (mem_univ z),
    se,sum_empty,add_zero] at w
  have t := w.trans (add_le_add u v)
  omega

end LeapsInBounds.Proofs.EdgeNeighborhood
