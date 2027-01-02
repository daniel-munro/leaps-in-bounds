module

public import LeapsInBounds.Proofs.BookRamsey719.Regular
public import LeapsInBounds.Proofs.BookRamsey719.Tax
public import LeapsInBounds.Proofs.BookRamsey719.Degree

@[expose] public section

/-!
# The maximum degree must be 23
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {k : ℤ} {o : V}

theorem force_regular (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ k) (ko : deg A o = k)
    (bk : beta 53 6 18 k = 0) (l : near A k o ≤ 0) : ∀ i, deg A i = k := by
  have z := row_eq A k o
  rw [bk,show loss A k o = 0 from sub_eq_zero.mpr ko.symm] at z
  have m : mass A k ≤ 0 := by linarith only [z,l,rn h o]
  intro i
  have s : loss A k i ≤ mass A k := single_le_sum (f:=loss A k)
    (fun j _ => sub_nonneg.mpr (mx j)) (mem_univ i)
  dsimp [loss] at s
  have := mx i
  omega

theorem large_excluded (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ k) (ko : deg A o = k)
    (nr : Nonregular A) : k ≤ 24 := by
  by_contra! hl
  by_cases e : k = 25
  · rw [e] at mx ko
    have b := root_budget h mx ko 16
    norm_num [budget] at b
    have t := charge h mx ko 4 (by decide) (by decide)
    linarith only [t,partial_le h 25 4 o,sn h o,b]
  by_cases f : k = 26
  · rw [f] at mx ko
    have b := root_budget h mx ko 18
    norm_num [budget] at b
    exact nr.2 (force_regular h mx ko (by decide) (by linarith only [b,sn h o]))
  have r := root_budget h mx ko (k-8)
  have a : 0 < (k-7)*(k-16)*(k-26) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  unfold budget at r
  linarith only [a,r,sn h o,near_nn h mx o]

theorem degree24 (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 24) (ko : deg A o = 24) : False := by
  have b := root_budget h mx ko 13
  have c := root_budget h mx ko 14
  norm_num [budget] at b c
  have n := sn h o
  have l : mass A 24 ≤ 62 := by
    have r := row_eq A 24 o
    norm_num [beta,loss,ko] at r
    have := rn h o
    omega
  have cap (x) : loss A 24 x ≤ 10 := by
    have r := loss_sq h mx x
    norm_num [beta] at r
    by_contra! t
    have lo : 11 ≤ loss A 24 x := by omega
    nlinarith only [r, l, lo, sq_nonneg (loss A 24 x-11)]
  have pt (x : V) (hx : x ∈ redNeighbors A o) : 9 ≤ 9*D A o x + 6*loss A 24 x := by
    by_contra! p
    have e := mem_redNeighbors.mp hx
    have r := dn h o x
    have := mx x
    unfold loss at p
    have q : common A o x = 6 := by have := red h e; omega
    have t := tax24 h mx cap ((missing_le h mx o x).trans (by omega))
    have z := edge_budget h e q 24 1 5
    norm_num [budgetE,phi,ko] at z
    have := fine_nn A o x 1 5
    have := gaps_nn h o x
    omega
  have z := sum_le_sum pt
  rw [sum_const, nsmul_eq_mul, card_redNeighbors h, ko, sum_add_distrib,
    ← mul_sum, ← mul_sum, spent_nei h, near_nei h] at z
  omega

theorem max_degree (h : Avoiding 6 18 A) (nr : Nonregular A) :
    (∀ i, deg A i ≤ 23) ∧ ∃ o, deg A o = 23 := by
  obtain ⟨u, _, hm⟩ := exists_max_image univ (deg A) univ_nonempty
  have mx (i) := hm i (mem_univ _)
  have hi := large_excluded h mx (rfl : deg A u = deg A u) nr
  have lo : 22 ≤ deg A u := by
    by_contra! small
    have s : (∑ i, beta 53 6 18 (deg A i)) < 0 := by
      refine sum_neg (fun i _ => ?_) univ_nonempty
      have a : deg A i ≤ 21 := by have := mx i; omega
      unfold beta
      norm_num
      nlinarith only [a, sq_nonneg (21-deg A i)]
    rw [← global_deficit_sum _ _ h.symm] at s
    exact not_lt_of_ge (sum_nonneg fun i _ => rn h i) s
  have d : deg A u = 23 := by
    by_cases e : deg A u = 24
    · exact False.elim (degree24 h (fun i => (mx i).trans e.le) e)
    by_cases f : deg A u = 22
    · have mx' := fun i => (mx i).trans f.le
      have b := root_budget h mx' f 10
      norm_num [budget] at b
      exact False.elim (nr.1 (force_regular h mx' f (by decide) (by linarith only [b,sn h u])))
    omega
  exact ⟨fun i => (mx i).trans d.le, u, d⟩

theorem price23 (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (ko : deg A o = 23) :
    7*spent A o + 8*near A 23 o ≤ 108 ∧ near A 23 o ≤ 13 ∧ ∀ i, loss A 23 i ≤ 6 := by
  have b := root_budget h mx ko 12
  norm_num [budget] at b
  have n := sn h o
  have l : mass A 23 ≤ 35 := by
    have r := row_eq A 23 o
    norm_num [beta,loss,ko] at r
    have := rn h o
    omega
  refine ⟨b,by omega,fun i => ?_⟩
  have r := loss_sq h mx i
  norm_num [beta] at r
  by_contra! t
  have lo : 7 ≤ loss A 23 i := by omega
  nlinarith only [r, l, lo, sq_nonneg (loss A 23 i-7)]
end LeapsInBounds.Proofs.BookRamsey719
