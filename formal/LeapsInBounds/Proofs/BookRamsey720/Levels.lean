module

public import LeapsInBounds.Proofs.BookRamsey720.Walk

@[expose] public section

/-!
# Every red degree is 22 or 23
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j : V}

variable (h : Avoiding 6 19 A)
include h

theorem cap (i : V) : deg A i ≤ 23 := (max_degree h).1 i

theorem budget23 (hi : deg A i = 23) : 6*spent A i + 10*near A 23 i ≤ 44 := by
  simpa [budget] using root_budget h (cap h) hi 11

theorem high_near (hi : deg A i = 23) : near A 23 i ≤ 4 := by
  have := budget23 h hi
  have := sn h i
  omega

omit h in
theorem high_row (hi : deg A i = 23) : row A i = 4 - mass A 23 + 2*near A 23 i := by
  simpa [beta,loss,hi] using row_eq A 23 i

omit h in
theorem low_row (li : deg A i = 22) : row A i = 1 - mass A 23 + 2*near A 23 i := by
  simpa [beta,loss,li] using row_eq A 23 i

theorem small_mass : mass A 23 ≤ 11 := by
  obtain ⟨o,ho⟩ := (max_degree h).2
  obtain ⟨m,hm⟩ := mass_odd h
  have := high_near h ho
  have := high_row ho
  have := rn h o
  omega

theorem two_loss (i : V) : 21 ≤ deg A i := by
  have z := loss_sq h (cap h) i
  norm_num [beta,loss] at z
  have := small_mass h
  by_contra! bad
  have d : deg A i ≤ 20 := by omega
  nlinarith only [this, z, d, sq_nonneg (20-deg A i)]

theorem high_neighbor (i : V) : ∃ x, A i x = 1 ∧ deg A x = 23 := by
  by_contra! no
  have p (x : V) (hx : x ∈ redNeighbors A i) : 1 ≤ loss A 23 x := by
    have e := no x (mem_redNeighbors.mp hx)
    have := cap h x
    unfold loss
    omega
  have s := sum_le_sum p
  rw [sum_const, nsmul_eq_mul, mul_one, card_redNeighbors h, near_nei h] at s
  have a := near_le h (cap h) i
  unfold loss at a
  have := small_mass h
  omega

theorem levels (j : V) : deg A j = 22 ∨ deg A j = 23 := by
  have lo := two_loss h j
  have hi := cap h j
  by_contra! bad
  have lj : deg A j = 21 := by omega
  obtain ⟨i,ji,hi⟩ := high_neighbor h j
  have ij := flip h ji
  have u := row_eq A 23 j
  norm_num [loss,beta,lj] at u
  have a := near_le h (cap h) j
  norm_num [loss,lj] at a
  have z := walk_eq h i j
  rw [red h ij, ij] at z
  norm_num [loss,hi,lj] at z
  linarith only [u, a, z, dn h i j, walk_le h i j, walk_nn h j i, high_row hi, rn h j,
    high_near h hi]

theorem mixed_red (hi : deg A i = 23) (lj : deg A j = 22) (e : A i j = 1) :
    5 + 4*D A i j ≤ row A i + row A j := by
  have z := walk_mixed h hi lj
  rw [e] at z
  linarith only [z, high_row hi, low_row lj, walk_nn h j i, walk_le h i j]

theorem mixed_blue (hi : deg A i = 23) (lj : deg A j = 22) (e : A i j = 0) :
    3 ≤ row A i + row A j ∧ 4*D A i j - 3 ≤ row A i + row A j := by
  have z := walk_mixed h hi lj
  rw [e] at z
  have a := walk_le h j i
  rw [dsymm h j i] at a
  constructor <;> linarith only [z, high_row hi, low_row lj, walk_nn h j i, walk_le h i j,
    walk_nn h i j, a]

theorem mixed (hi : deg A i = 23) (lj : deg A j = 22) :
    3 + 2*A i j ≤ row A i + row A j := by
  rcases h.binary i j with e|e
  · rw [e]
    linarith only [(mixed_blue h hi lj e).1]
  rw [e]
  linarith only [mixed_red h hi lj e, dn h i j]

end LeapsInBounds.Proofs.BookRamsey720
