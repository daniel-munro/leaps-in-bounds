module

public import LeapsInBounds.Proofs.BookRamsey720.Pages

@[expose] public section

/-!
# Only maximum red degree 23 can remain
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {k : ℤ} {o : V}

def truncated (A : Graph) (k t : ℤ) (i : V) := min (loss A k i) t
def partialLoss (A : Graph) (k t : ℤ) (o : V) := ∑ i ∈ redNeighbors A o, truncated A k t i

theorem triangle (h : Avoiding 6 19 A) {x y z : V}
    (xy : A x y = 1) (xz : A x z = 1) (yz : A y z = 1) :
    deg A x + deg A y + deg A z ≤ 73 := by
  have r := BookRamseyRow4.tri_sum h x y z
  norm_num at r
  linarith [h.red_cap _ _ xy, h.red_cap _ _ xz, h.red_cap _ _ yz]

/-- Each neighbour is in at most six ordered pairs in either position. -/
theorem charge (h : Avoiding 6 19 A) (mx : ∀ i, deg A i ≤ k) (ko : deg A o = k)
    (t : ℤ) (tn : 0 ≤ t) (td : t ≤ 3*k-73) :
    t*(6*k-spent A o) ≤ 12*partialLoss A k t o := by
  let s := redNeighbors A o
  let f := truncated A k t
  have nn (x : V) : 0 ≤ f x := le_min (sub_nonneg.mpr (mx x)) tn
  have sc : (s.card:ℤ) = k := (card_redNeighbors h o).trans ko
  have pt (i : V) (hi : i ∈ s) (j : V) (hj : j ∈ s) :
      t*A i j ≤ A i j * f i + A i j * f j := by
    rcases h.binary i j with e|e
    · simp [e]
    have z := triangle h (mem_redNeighbors.mp hi) (mem_redNeighbors.mp hj) e
    rw [e, mul_one, one_mul, one_mul]
    dsimp [f, truncated, loss]
    have := mx i
    have := mx j
    omega
  have z := sum_le_sum (s:=s) fun i hi => sum_le_sum (s:=s) fun j hj => pt i hi j hj
  have cc (i : V) (hi : i ∈ s) : contacts A s i = 6 - D A o i := by
    rw [contacts_nei h, red h (mem_redNeighbors.mp hi)]
  have u : (∑ i ∈ s, ∑ j ∈ s, A i j) = 6*k-spent A o := by
    change ∑ i ∈ s, contacts A s i = _
    rw [sum_congr rfl cc, sum_sub_distrib, sum_const, nsmul_eq_mul, sc, mul_comm k,
      show (∑ i ∈ s, D A o i) = spent A o from spent_nei h o]
  have q : (∑ i ∈ s, ∑ j ∈ s, A i j * f i) = ∑ i ∈ s, contacts A s i * f i := by
    simp only [contacts, sum_mul]
  have r : (∑ i ∈ s, contacts A s i * f i) ≤ 6*partialLoss A k t o := by
    rw [partialLoss, mul_sum]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (nn i)
    rw [cc i hi]
    exact sub_le_self _ (dn h o i)
  simp only [sum_add_distrib, ← mul_sum] at z
  rw [u, q, contacts_trans s h f] at z
  linarith only [r,z]

theorem partial_le (h : Avoiding 6 19 A) (k t : ℤ) (o : V) :
    partialLoss A k t o ≤ near A k o := by
  rw [← near_nei h]
  exact sum_le_sum fun i _ => min_le_left _ _

theorem large_excluded (h : Avoiding 6 19 A) (mx : ∀ i, deg A i ≤ k) (ko : deg A o = k) :
    k ≤ 25 := by
  by_contra! hl
  have bk : budget k (k-9) ≤ 170 := by
    have m : 0 ≤ k - 26 := by omega
    unfold budget
    nlinarith only [m, sq_nonneg (k-26), mul_nonneg m (sq_nonneg (k-26))]
  have r := (root_budget h mx ko (k-9)).trans bk
  have c := charge h mx ko 5 (by decide) (by omega)
  linarith only [r, c, partial_le h k 5 o, sn h o, hl]

theorem degree24 (h : Avoiding 6 19 A) (mx : ∀ i, deg A i ≤ 24) (ko : deg A o = 24) : False := by
  have b : 8*spent A o + 8*near A 24 o ≤ 156 := by
    simpa [budget] using root_budget h mx ko 13
  have l : mass A 24 ≤ 50 := by
    have r := row_eq A 24 o
    norm_num [beta, loss, ko] at r
    have := rn h o
    have := sn h o
    omega
  have bound (x : V) (_ : A o x = 1) : 17 ≤ deg A x := by
    have r := loss_sq h mx x
    norm_num [beta, loss] at r
    by_contra! small
    have : deg A x ≤ 16 := by omega
    nlinarith only [r, l, this, sq_nonneg (16-deg A x)]
  have pt (x : V) (hx : x ∈ redNeighbors A o) : 1 ≤ D A o x + loss A 24 x := by
    have e := mem_redNeighbors.mp hx
    have r := dn h o x
    have := mx x
    unfold loss
    by_cases p : deg A x = 24
    · have := six_pages h e (by omega) bound
      omega
    omega
  have z := sum_le_sum pt
  rw [sum_const, nsmul_eq_mul, card_redNeighbors h, ko, sum_add_distrib, spent_nei h, near_nei h] at z
  omega

theorem degree25 (h : Avoiding 6 19 A) (mx : ∀ i, deg A i ≤ 25) (ko : deg A o = 25) : False := by
  have b : 8*spent A o + 8*near A 25 o ≤ 240 := by
    simpa [budget] using root_budget h mx ko 14
  have c := charge h mx ko 2 (by decide) (by decide)
  have n := sn h o
  have bound (x : V) (hx : A o x = 1) : 17 ≤ deg A x := by
    have ex : loss A 25 x - truncated A 25 2 x ≤
        ∑ i ∈ redNeighbors A o, (loss A 25 i - truncated A 25 2 i) :=
      single_le_sum (f:=fun i => loss A 25 i - truncated A 25 2 i)
        (fun i _ => sub_nonneg.mpr (min_le_left _ _)) (mem_redNeighbors.mpr hx)
    rw [sum_sub_distrib, near_nei h] at ex
    change _ ≤ near A 25 o - partialLoss A 25 2 o at ex
    unfold truncated loss at ex
    omega
  have pt (x : V) (hx : x ∈ redNeighbors A o) : 2 ≤ 2*D A o x + loss A 25 x := by
    have e := mem_redNeighbors.mp hx
    have r := dn h o x
    have := mx x
    unfold loss
    by_cases p : 24 ≤ deg A x
    · have := six_pages h e (by omega) bound
      omega
    omega
  have z := sum_le_sum pt
  rw [sum_const, nsmul_eq_mul, card_redNeighbors h, ko, sum_add_distrib, ← mul_sum, spent_nei h,
    near_nei h] at z
  have := partial_le h 25 2 o
  omega

theorem max_degree (h : Avoiding 6 19 A) :
    (∀ i, deg A i ≤ 23) ∧ ∃ o, deg A o = 23 := by
  obtain ⟨u, _, hm⟩ := exists_max_image univ (deg A) univ_nonempty
  have mx (i) := hm i (mem_univ _)
  have hi := large_excluded h mx (rfl : deg A u = deg A u)
  have lo : 23 ≤ deg A u := by
    by_contra! small
    have s : (∑ i, beta 55 6 19 (deg A i)) < 0 := by
      refine sum_neg (fun i _ => ?_) univ_nonempty
      have a : deg A i ≤ 22 := by have := mx i; omega
      unfold beta
      norm_num
      nlinarith only [a, sq_nonneg (22-deg A i)]
    rw [← global_deficit_sum _ _ h.symm] at s
    exact not_lt_of_ge (sum_nonneg fun i _ => rn h i) s
  have d : deg A u = 23 := by
    by_cases e : deg A u = 24
    · exact False.elim (degree24 h (fun i => (mx i).trans e.le) e)
    by_cases f : deg A u = 25
    · exact False.elim (degree25 h (fun i => (mx i).trans f.le) f)
    omega
  exact ⟨fun i => (mx i).trans d.le, u, d⟩

end LeapsInBounds.Proofs.BookRamsey720
