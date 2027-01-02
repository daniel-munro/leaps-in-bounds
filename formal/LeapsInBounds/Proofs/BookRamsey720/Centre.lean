module

public import LeapsInBounds.Proofs.BookRamsey720.Moments

@[expose] public section

/-!
# One universal vertex among five vertices of degree 22
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j x u : V}

variable (h : Avoiding 6 19 A) (m : mass A 23 = 5) (t : inside A = 16)
include h m t

omit t in
theorem five_min (lj : deg A j = 22) : 3 ≤ near A 23 j := by
  have := strict_low h (by omega) lj
  omega

theorem centre : ∃ u, deg A u = 22 ∧ near A 23 u = 4 := by
  by_contra! none
  have p (j : V) (hj : j ∈ low A) : near A 23 j ≤ 3 := by
    have lj := mem_low.mp hj
    have := near_lt h lj
    have := none j lj
    omega
  have r := sum_le_sum p
  rw [sum_const, nsmul_eq_mul, low_card h, ← inside] at r
  omega

theorem peripheral (lu : deg A u = 22) (cu : near A 23 u = 4)
    (lj : deg A j = 22) (ne : j ≠ u) : near A 23 j = 3 := by
  let f := fun x => near A 23 x - 3
  have n (x : V) (hx : x ∈ low A) : 0 ≤ f x :=
    sub_nonneg.mpr (five_min h m (mem_low.mp hx))
  have a := sum_pair n (mem_low.mpr lj) (mem_low.mpr lu) ne
  dsimp [f] at a
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, low_card h, ← inside] at a
  have := five_min h m lj
  omega

theorem leaf : ∃ x, deg A x = 23 ∧ near A 23 x = 1 := by
  by_contra! none
  have p (x : V) (hx : x ∈ high A) : 2 ≤ near A 23 x := by
    have hi := mem_high.mp hx
    have := high_row hi
    have := rn h x
    have := none x hi
    omega
  have z := sum_le_sum p
  rw [sum_const, nsmul_eq_mul, high_card h, high_near_sum h] at z
  omega

omit t in
theorem leaf_miss (hi : deg A i = 23) (ci : near A 23 i = 1)
    (lj : deg A j = 22) (cj : near A 23 j = 3) : A i j = 0 := by
  have := high_row hi
  have := low_row lj
  have := mixed h hi lj
  have := h.binary i j
  omega

theorem per_free (lj : deg A j = 22) (cj : near A 23 j = 3)
    (lx : deg A x = 22) (cx : near A 23 x = 3) : D A j x = 0 := by
  obtain ⟨i, hi, ci⟩ := leaf h m t
  have e := leaf_miss h m hi ci lj cj
  have r := walk_union h (x:=x) (j:=i) (by intro e; rw [e] at lx; omega)
    (leaf_miss h m hi ci lx cx) j
  have b := walk_mixed h hi lj
  rw [e, dsymm h i j] at b
  have := low_row lj
  have := walk_nn h i j
  have := dn h j x
  omega

omit t in
theorem per_tight (hi : deg A i = 23) (lj : deg A j = 22) (cj : near A 23 j = 3)
    (ij : A i j = 1) : D A i j = 0 := by
  have := low_row lj
  have := high_row hi
  have := mixed_red h hi lj ij
  have := budget23 h hi
  have := ds h ij
  have := dn h i j
  omega

variable (lu : deg A u = 22) (cu : near A 23 u = 4)
include lu cu

omit t in
theorem centre_edge (lj : deg A j = 22) (ne : j ≠ u) : A u j = 1 :=
  all_other h lu (by omega) lj ne.symm

theorem per_spent (lj : deg A j = 22) (cj : near A 23 j = 3) (ne : j ≠ u) :
    spent A j = D A j u := by
  have p (x : V) : A j x * D A j x = (if x=u then D A j u else 0) := by
    by_cases e : x = u
    · subst x; rw [flip h (centre_edge h m lu cu lj ne)]; simp
    rw [ite_eq_right e]
    rcases levels h x with lx|hx
    · rw [per_free h m t lj cj lx (peripheral h m t lu cu lx e),mul_zero]
    rcases h.binary j x with b|b
    · rw [b,zero_mul]
    rw [dsymm h j x, per_tight h m hx lj cj (flip h b), mul_zero]
  rw [spent, sum_congr rfl (fun x _ => p x)]
  simp

omit t in
theorem sparse_pair (lj : deg A j = 22) (cj : near A 23 j = 3) (ne : j ≠ u)
    (iu : A i u = 1) (ij : A i j = 1) : near A 23 i ≤ 3 := by
  have ju := flip h (centre_edge h m lu cu lj ne)
  have p (x : V) (hx : x ∈ low A) :
      A j x + A i x ≤ 1 + (if u=x then 1 else 0) := by
    by_cases e : u = x
    · have := bit h j x; have := bit h i x; rw [ite_eq_left e]; omega
    rw [ite_eq_right e]
    rcases h.binary j x with a|a <;> rcases h.binary i x with b|b
    · omega
    · omega
    · omega
    exact (no_four h ij iu b ju a (centre_edge h m lu cu (mem_low.mp hx) (Ne.symm e))).elim
  have r := sum_le_sum p
  rw [sum_add_distrib,sum_add_distrib,low_count h,low_count h,sum_const,nsmul_eq_mul,low_card h,
    sum_ite_eq,ite_eq_left (mem_low.mpr lu)] at r
  omega

theorem centre_zero (lj : deg A j = 22) : D A u j = 0 := by
  by_cases ne : j = u
  · rw [ne,dd h]
  have cj := peripheral h m t lu cu lj ne
  have ju := flip h (centre_edge h m lu cu lj ne)
  obtain ⟨d,ed⟩ := spent_even h j
  rw [per_spent h m t lu cu lj cj ne] at ed
  have := low_row lj
  have := dn h j u
  have := dw h j u
  rw [dsymm h]
  by_contra! bad
  have d2 : D A j u = 2 := by omega
  have someHigh : ∃ x ∈ high A, A j x = 1 ∧ A u x = 1 := by
    by_contra! no
    have a : ∑ x ∈ high A, A j x * A x u = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rcases h.binary j x with e|e
      · rw [e, zero_mul]
      rw [h.symm x u,(h.binary u x).resolve_right (no x hx e),mul_zero]
    have b : ∑ x ∈ low A, A j x * A x u ≤ near A 23 j := by
      rw [← low_count h]
      exact sum_le_sum fun x _ => mul_le_of_le_one_right (nonneg h j x) (bit h x u)
    have r := sum_split h (fun x => A j x * A x u)
    rw [a, add_zero] at r
    change _ = common A j u at r
    rw [red h ju] at r
    omega
  obtain ⟨i,hi,ji,ui⟩ := someHigh
  have hi' := mem_high.mp hi
  have b := walk_mixed h hi' lj
  rw [flip h ji] at b
  have := sparse_pair h m lu cu lj cj ne (flip h ui) (flip h ji)
  have := walk_single h (flip h ui) j
  have := walk_le h i j
  have := high_row hi'
  have := dn h i j
  omega

end LeapsInBounds.Proofs.BookRamsey720
