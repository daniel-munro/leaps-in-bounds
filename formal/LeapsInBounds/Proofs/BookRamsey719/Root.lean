module

public import LeapsInBounds.Proofs.BookRamsey719.Counting

@[expose] public section

/-!
# A degree budget from the neighbourhood of a maximum-degree vertex
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {k : ℤ} {o : V}

def budget (k t : ℤ) := k*(k-7)*(2*k-34-2*t) + (52-k)*t*(t+1)

theorem rounded_strong (s : Finset V) (h : Avoiding 6 18 A) (t : ℤ) :
    (∑ i, (contacts A s i - t)*(contacts A s i - t - 1)) + unused A s ≤
      (∑ x ∈ s, ((2*deg A x-33)*(s.card-1:ℤ) + (39-2*deg A x)*contacts A s x - 2*t*deg A x))
        + 53*t*(t+1) := by
  have e (i : V) : (contacts A s i - t)*(contacts A s i - t - 1) =
      contacts A s i*(contacts A s i - 1) - 2*t*contacts A s i + t*(t+1) := by ring
  rw [sum_congr rfl (fun i _ => e i)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, contacts_sum s h, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  have c := second_bound s h
  rw [sum_add_distrib] at c
  linarith only [c]

theorem rounded (s : Finset V) (h : Avoiding 6 18 A) (t : ℤ) :
    (∑ i, (contacts A s i - t)*(contacts A s i - t - 1)) ≤
      (∑ x ∈ s, ((2*deg A x-33)*(s.card-1:ℤ) + (39-2*deg A x)*contacts A s x - 2*t*deg A x))
        + 53*t*(t+1) := by
  exact (le_add_of_nonneg_right (unused_nn h s)).trans (rounded_strong s h t)

private theorem price (k t d b : ℤ) (mx : d ≤ k) (bn : 0 ≤ b) :
    (2*d-33)*(k-1) + (39-2*d)*(6-b) - 2*t*d -
      (6-b-t)*(6-b-t-1) ≤
    (2*k^2-2*k*t-47*k-t^2+11*t+237) - (2*t+29-2*k)*b - 2*(k-7-t)*(k-d) := by
  nlinarith only [BookRamseyRow4.quad_ge b 0, mul_nonneg (sub_nonneg.mpr mx) bn]

theorem root_strong (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ k) (ko : deg A o = k) (t : ℤ) :
    (2*t+29-2*k)*spent A o + 2*(k-7-t)*near A k o + unused A (redNeighbors A o) ≤ budget k t := by
  let s := redNeighbors A o
  let w := fun i => (contacts A s i - t)*(contacts A s i - t - 1)
  have wn (i : V) : 0 ≤ w i := by
    dsimp [w]
    linarith only [BookRamseyRow4.quad_ge (contacts A s i - t) 0]
  have no : o ∉ s := by simp [s, h.loopless]
  have sc : (s.card:ℤ) = k := (card_redNeighbors h o).trans ko
  have wo : contacts A s o = k := by
    rw [contacts]
    calc
      _ = ∑ _x ∈ s, (1:ℤ) := sum_congr rfl fun _ hx => mem_redNeighbors.mp hx
      _ = k := by rw [sum_const, nsmul_eq_mul, sc, mul_one]
  have a : w o + ∑ i ∈ s, w i ≤ ∑ i, w i := by
    rw [← sum_insert no]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => wn i)
  have r := (add_le_add_left a (unused A s)).trans (rounded_strong s h t)
  rw [sc] at r
  have b (i : V) (hi : i ∈ s) :
      (2*deg A i-33)*(k-1) + (39-2*deg A i)*contacts A s i - 2*t*deg A i - w i ≤
      (2*k^2-2*k*t-47*k-t^2+11*t+237) - (2*t+29-2*k)*D A o i - 2*(k-7-t)*loss A k i := by
    have co : contacts A s i = 6 - D A o i := by
      rw [contacts_nei h, red h (mem_redNeighbors.mp hi)]
    dsimp [w]
    rw [co]
    exact price k t _ _ (mx i) (dn h o i)
  have allb := sum_le_sum b
  have snb : ∑ i ∈ s, D A o i = spent A o := spent_nei h o
  have sno : ∑ i ∈ s, loss A k i = near A k o := near_nei h k o
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, snb, sno, sc] at allb r
  have wo' : w o = (k-t)*(k-t-1) := by dsimp [w]; rw [wo]
  change _ + unused A s ≤ _
  unfold budget
  linarith only [r, allb, wo']

theorem root_budget (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ k) (ko : deg A o = k) (t : ℤ) :
    (2*t+29-2*k)*spent A o + 2*(k-7-t)*near A k o ≤ budget k t := by
  exact (le_add_of_nonneg_right (unused_nn h _)).trans (root_strong h mx ko t)

end LeapsInBounds.Proofs.BookRamsey719
