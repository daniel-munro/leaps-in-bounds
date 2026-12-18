import LeapsInBounds.Proofs.A25.Moments

namespace A25
open Finset
set_option maxHeartbeats 4000000

def ones {m : ℕ} (x : Code m) (k : J) : ℤ := ∑ i, bit (x i k)
def ev {m : ℕ} (x : Code m) (k : J) : ℤ := 1-ones x k % 2

theorem s_eq {m : ℕ} (x : Code m) (k : J) : s x k = (m:ℤ)-2*ones x k := by
  have h (i : Fin m) : X x i k = 1-2*bit (x i k) := by
    cases hi : x i k <;> simp [X,sg,bit,hi]
  simp [s,ones,h,sum_sub_distrib,← mul_sum]

theorem t_eq {m : ℕ} (x : Code m) (k l : J) :
    t x k l = (m:ℤ)-2*ones x k-2*ones x l+
      4*(∑ i, bit (x i k)*bit (x i l)) := by
  have q (a b : Bool) : sg a*sg b = 1-2*bit a-2*bit b+4*(bit a*bit b) := by
    cases a <;> cases b <;> decide
  simp only [t,X,q,sum_add_distrib,sum_sub_distrib,← mul_sum]
  simp [ones]

theorem tdiag {m : ℕ} (x : Code m) (k : J) : t x k k = (m:ℤ) := by
  unfold t
  have q (i : Fin m) : X x i k * X x i k = 1 := by
    cases hi : x i k <;> simp [X,sg,bit,hi]
  simp [q]

lemma sq_ge_one_of_odd {z : ℤ} (h : z % 2 = 1) : 1 ≤ z^2 := by
  have hz : z ≠ 0 := by intro e; subst z; norm_num at h
  have hz' : z ≤ -1 ∨ 1 ≤ z := by omega
  rcases hz' with hz'|hz' <;> nlinarith

lemma sq_ge_four_of_two_mod_four {z : ℤ} (h : z % 4 = 2) : 4 ≤ z^2 := by
  have hz' : z ≤ -2 ∨ 2 ≤ z := by omega
  rcases hz' with hz'|hz' <;> nlinarith

lemma a_small54 (x : Code 54) (k : J) : 4*ev x k ≤ (s x k)^2 := by
  rw [s_eq]
  rcases Int.emod_two_eq_zero_or_one (ones x k) with h|h
  · have hz : (54-2*ones x k) % 4 = 2 := by omega
    have hs := sq_ge_four_of_two_mod_four hz
    simpa [ev,h] using hs
  · simp [ev,h]
    exact sq_nonneg _

lemma off54_even (x : Code 54) (k l : J)
    (hk : ones x k % 2 = 0) (hl : ones x l % 2 = 0) : 4 ≤ (t x k l)^2 := by
  apply sq_ge_four_of_two_mod_four
  rw [t_eq]
  omega
lemma off54_odd (x : Code 54) (k l : J)
    (hk : ones x k % 2 = 1) (hl : ones x l % 2 = 1) : 4 ≤ (t x k l)^2 := by
  apply sq_ge_four_of_two_mod_four
  rw [t_eq]
  omega

theorem small_pair54 (x : Code 54) (k l : J) :
    4*(1-ev x k-ev x l+2*ev x k*ev x l)+(if k=l then (2912:ℤ) else 0) ≤ (t x k l)^2 := by
  by_cases kl : k=l
  · subst l
    rcases Int.emod_two_eq_zero_or_one (ones x k) with h|h <;> norm_num [tdiag,ev,h]
  rcases Int.emod_two_eq_zero_or_one (ones x k) with hk|hk <;>
    rcases Int.emod_two_eq_zero_or_one (ones x l) with hl|hl
  · simpa [ev,kl,hk,hl] using off54_even x k l hk hl
  · simp [ev,kl,hk,hl]; exact sq_nonneg _
  · simp [ev,kl,hk,hl]; exact sq_nonneg _
  · simpa [ev,kl,hk,hl] using off54_odd x k l hk hl

theorem columns54 {x : Code 54} (g : Good x) : 576 ≤ B x ∧ 800 ≤ B x+5*A x := by
  let k : ℤ := ∑ a, ev x a
  have k0 : 0 ≤ k := by apply sum_nonneg; intro a _; unfold ev; omega
  have ku : k ≤ 25 := by
    have := sum_le_sum (s := (univ : Finset J)) (fun a _ => show ev x a ≤ 1 by unfold ev; omega)
    simpa [k] using this
  have low : 4*(625-50*k+2*k^2)+25*2912 ≤ energy x := by
    apply le_trans _ (sum_le_sum (fun a _ => sum_le_sum (fun b _ => small_pair54 x a b)))
    simp only [sum_add_distrib,← mul_sum,← sum_mul]
    simp [k]
    simp only [← mul_sum]
    ring_nf
    exact le_rfl
  rw [energy_eq g] at low
  norm_num at low
  have aa : 4*k ≤ A x := by
    have := sum_le_sum (s := (univ : Finset J)) (fun a _ => a_small54 x a)
    simpa [A,k,← mul_sum] using this
  have hb : 4*k^2-100*k+1200 ≤ B x := by nlinarith [low]
  have q : k ≤ 12 ∨ 13 ≤ k := by omega
  constructor
  · rcases q with q|q
    · nlinarith [mul_nonneg (show 0 ≤ 12-k by omega) (show 0 ≤ 13-k by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ k-12 by omega) (show 0 ≤ k-13 by omega)]
  · nlinarith [aa, sq_nonneg (k-10)]

/-- For 55 rows every column sum and cross moment is odd, hence nonzero. -/
theorem a_small55 (x : Code 55) (k : J) : 1 ≤ (s x k)^2 := by
  apply sq_ge_one_of_odd
  rw [s_eq]
  omega

theorem small_pair55 (x : Code 55) (k l : J) :
    1+(if k=l then (3024:ℤ) else 0) ≤ (t x k l)^2 := by
  by_cases kl : k=l
  · subst l; norm_num [tdiag]
  · simp only [kl, ite_false, add_zero]
    apply sq_ge_one_of_odd
    rw [t_eq]
    omega

theorem columns55 {x : Code 55} (g : Good x) : 300 ≤ B x ∧ 425 ≤ B x+5*A x := by
  have low : 25*3025+25*24 ≤ energy x := by
    apply le_trans _ (sum_le_sum (fun a _ => sum_le_sum (fun b _ => small_pair55 x a b)))
    simp [sum_add_distrib]
  rw [energy_eq g] at low
  have aa : 25 ≤ A x := by
    have := sum_le_sum (s := (univ : Finset J)) (fun a _ => a_small55 x a)
    simpa [A] using this
  omega

end A25
