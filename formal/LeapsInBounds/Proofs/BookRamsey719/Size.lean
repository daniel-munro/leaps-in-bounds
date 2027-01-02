module

public import LeapsInBounds.Proofs.BookRamsey719.Distance

@[expose] public section

/-!
# The graph on the good neighbours has at most seventeen vertices
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o i : V}

def total (A : Graph) (o : V) := ∑ i ∈ good A o, count A o i
def squares (A : Graph) (o : V) := ∑ i ∈ good A o, (count A o i)^2

variable (h : Avoiding 6 18 A)
include h

theorem even_total (o : V) : Even (total A o) := by
  let s := good A o
  let f (i j : V) := if i ∈ s ∧ j ∈ s then A i j else 0
  have fs (i j : V) : f i j = f j i := by simp only [f,and_comm,h.symm j i]
  have fd (i : V) : f i i = 0 := by simp [f,h.loopless]
  obtain ⟨k,t⟩ := BookRamsey520.even_sym_sum f fs fd
  have eq (i : V) : ∑ j, f i j = if i ∈ s then contacts A s i else 0 := by
    by_cases hi : i ∈ s
    · simp only [f, hi, true_and, ite_true, ← sum_filter, filter_mem_eq_inter, univ_inter, contacts]
    simp [f,hi]
  simp_rw [eq] at t
  rw [← sum_filter,filter_mem_eq_inter,univ_inter] at t
  exact ⟨k, by change ∑ i ∈ s, contacts A s i = _; rw [t]⟩

theorem local_degree (hi : i ∈ redNeighbors A o) : count A o i ≤ 6 := by
  refine (contacts_le h (good_sub A o) i).trans ?_
  rw [contacts_nei h]
  exact h.red_cap o i (mem_redNeighbors.mp hi)

theorem total_min (ho : deg A o = 23) : 12*(good A o).card - (138:ℤ) ≤ total A o := by
  let s := good A o
  let f := fringe A o
  have l : (∑ j ∈ f, contacts A s j) ≤ (f.card:ℤ)*6 := by
    have z := sum_le_sum (s:=f) fun i hi => local_degree h (sdiff_subset hi)
    rwa [sum_const,nsmul_eq_mul] at z
  have u := split_set A o (contacts A s)
  rw [exchange h (redNeighbors A o) s] at u
  have x (i) (hi : i ∈ s) : contacts A (redNeighbors A o) i = 6 :=
    (contacts_nei h o i).trans (mem_good.mp hi).2.2
  have r := sum_congr rfl x
  rw [sum_const,nsmul_eq_mul] at r
  have z := fringe_card h ho
  unfold s f at l
  unfold s at r u
  unfold total count
  linarith only [r,u,l,z]

variable (mx : ∀ i, deg A i ≤ 23) (ho : deg A o = 23)
include mx ho

theorem total_square :
    squares A o ≤ (good A o).card*((good A o).card-1:ℤ) := by
  have r := sum_le_sum (s:=good A o) (fun i hi => dist_budget h mx ho hi)
  rw [contacts_trans _ h (count A o), sum_const,nsmul_eq_mul] at r
  simpa only [squares,sq,count] using r

theorem size_max : (good A o).card ≤ 17 := by
  let s := good A o
  have a := total_square h mx ho
  have b := total_min h ho
  have c := sum_le_sum (s:=s) fun i _ =>
    show 8*count A o i - 16 ≤ (count A o i)^2 by nlinarith [sq_nonneg (count A o i-4)]
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at c
  change 8*total A o - (s.card:ℤ)*16 ≤ squares A o at c
  have hi : (s.card:ℤ) ≤ 23 := by
    have := card_le_card (good_sub A o)
    have k := (card_redNeighbors h o).trans ho
    unfold s; omega
  by_contra! large
  have lo : 18 ≤ (s.card:ℤ) := by unfold s; omega
  unfold s at c hi lo
  nlinarith only [a,b,c,lo,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
end LeapsInBounds.Proofs.BookRamsey719
