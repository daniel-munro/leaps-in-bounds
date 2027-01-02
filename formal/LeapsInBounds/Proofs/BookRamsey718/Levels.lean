module

public import LeapsInBounds.Proofs.BookRamsey718.Degree
public import LeapsInBounds.Proofs.BookRamsey718.Pages

@[expose] public section

/-!
# Reduction to maximum degree 22
-/

namespace LeapsInBounds.Proofs.BookRamsey718

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {k : ℤ} {o v : V}

theorem large_excluded (h : Avoiding 6 17 A) (mx : ∀ i, deg A i ≤ k) (ko : deg A o = k) :
    k ≤ 23 := by
  by_contra! hl
  by_cases e : k = 24
  · rw [e] at mx ko
    have b := root_budget h mx ko 14
    norm_num [budget] at b
    have t := charge h mx ko 3 (by decide) (by decide)
    linarith only [t,partial_le h 24 3 o,sn h o,b]
  by_cases e : k = 25
  · rw [e] at mx ko
    have b := root_budget h mx ko 17
    norm_num [budget] at b
    have t := charge h mx ko 6 (by decide) (by decide)
    linarith only [t,partial_le h 25 6 o,sn h o,b]
  have r := root_budget h mx ko (k-8)
  have a : 0 < (k-7)*(k-16)*(k-25) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  unfold budget at r
  linarith only [a,r,sn h o,near_nn h mx o]

theorem cn (h : Avoiding 6 17 A) (s : Finset V) (x : V) : 0 ≤ contacts A s x :=
  sum_nonneg fun y _ => nonneg h x y

private theorem tax23 (h : Avoiding 6 17 A) (cap : ∀ i, loss A 23 i ≤ 8)
    (s : Finset V) (sc : (s.card:ℤ) = 6) :
    ∑ i ∈ s, tax A s 23 1 5 i ≤ 12 := by
  have ub (i : V) (_ : i ∈ s) : tax A s 23 1 5 i ≤ 2 := by
    have g := phi_nn 1 (contacts A s i)
    unfold phi at g
    dsimp only [tax]
    nlinarith only [g, mul_nonneg (sub_nonneg.mpr (cap i)) (cn h s i)]
  have := sum_le_sum ub
  rw [sum_const, nsmul_eq_mul, sc] at this
  exact this

theorem degree23 (h : Avoiding 6 17 A) (mx : ∀ i, deg A i ≤ 23) (ko : deg A o = 23) : False := by
  have b := root_budget h mx ko 13
  norm_num [budget] at b
  have n := sn h o
  have l : mass A 23 ≤ 52 := by
    have r := row_eq A 23 o
    norm_num [beta,loss,ko] at r
    have := rn h o
    omega
  have cap (x) : loss A 23 x ≤ 8 := by
    have r := loss_sq h mx x
    norm_num [beta] at r
    by_contra! t
    have lo : 9 ≤ loss A 23 x := by omega
    nlinarith only [r, l, lo, sq_nonneg (loss A 23 x-9)]
  have pt (x : V) (hx : x ∈ redNeighbors A o) : 6 ≤ 8*D A o x + 6*loss A 23 x := by
    by_contra! p
    have e := mem_redNeighbors.mp hx
    have r := dn h o x
    have := mx x
    unfold loss at p
    have q : common A o x = 6 := by have := red h e; omega
    have dx : deg A x = 23 := by omega
    have t := tax23 h cap (pages A o x) ((card_redCommon h o x).trans q)
    have z := edge_budget h e q 23 1 5
    norm_num [budgetE,phi,ko,dx] at z
    have := fine_nn A o x 1 5
    have := gaps_nn h o x
    linarith!
  have z := sum_le_sum pt
  rw [sum_const, nsmul_eq_mul, card_redNeighbors h, ko, sum_add_distrib,
    ← mul_sum, ← mul_sum, spent_nei h, near_nei h] at z
  omega

theorem max_degree (h : Avoiding 6 17 A) :
    (∀ i, deg A i ≤ 22) ∧ ∃ o, deg A o = 22 := by
  obtain ⟨u, _, hm⟩ := exists_max_image univ (deg A) univ_nonempty
  have mx (i) := hm i (mem_univ _)
  have hi := large_excluded h mx (rfl : deg A u = deg A u)
  have lo : 22 ≤ deg A u := by
    by_contra! small
    have s : (∑ i, beta 51 6 17 (deg A i)) < 0 := by
      refine sum_neg (fun i _ => ?_) univ_nonempty
      have a : deg A i ≤ 21 := by have := mx i; omega
      unfold beta
      norm_num
      nlinarith only [a, sq_nonneg (21-deg A i)]
    rw [← global_deficit_sum _ _ h.symm] at s
    exact not_lt_of_ge (sum_nonneg fun i _ => rn h i) s
  have d : deg A u = 22 := by
    by_cases e : deg A u = 23
    · exact False.elim (degree23 h (fun i => (mx i).trans e.le) e)
    omega
  exact ⟨fun i => (mx i).trans d.le, u, d⟩

theorem price22 (h : Avoiding 6 17 A) (mx : ∀ i, deg A i ≤ 22) (ko : deg A o = 22) :
    6*spent A o + 8*near A 22 o ≤ 66 ∧ mass A 22 ≤ 22 ∧ ∀ i, loss A 22 i ≤ 4 := by
  have b := root_budget h mx ko 11
  norm_num [budget] at b
  have n := sn h o
  have l : mass A 22 ≤ 22 := by
    have r := row_eq A 22 o
    norm_num [beta,loss,ko] at r
    have := rn h o
    omega
  refine ⟨b,l,fun i => ?_⟩
  have r := loss_sq h mx i
  norm_num [beta] at r
  by_contra! t
  have lo : 5 ≤ loss A 22 i := by omega
  nlinarith only [r, l, lo, sq_nonneg (loss A 22 i-5)]

theorem gaps_le (h : Avoiding 6 17 A) (cap : ∀ i, loss A 22 i ≤ 4)
    (e : A o v = 1) (ho : deg A o = 22) (hv : deg A v = 22)
    (q : common A o v = 6) : gaps A o v ≤ 3 := by
  let s := pages A o v
  have t : ∑ i ∈ s, tax A s 22 1 5 i ≤ 0 := by
    refine sum_nonpos fun i _ => ?_
    have g := phi_nn 0 (contacts A s i)
    unfold phi at g
    dsimp only [tax]
    nlinarith only [g,cn h s i,mul_nonneg (sub_nonneg.mpr (cap i)) (cn h s i)]
  have z := edge_budget h e q 22 1 5
  norm_num [budgetE,phi,ho,hv] at z
  have := fine_nn A o v 1 5
  unfold s at t
  omega
end LeapsInBounds.Proofs.BookRamsey718
