module

public import LeapsInBounds.Proofs.BookRamsey720.Moments

@[expose] public section

/-!
# If there are three low vertices they form a triangle
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j x : V}

variable (h : Avoiding 6 19 A) (m : mass A 23 = 3)
include h m

theorem tri_low (lj : deg A j = 22) : near A 23 j = 2 := by
  have := strict_low h (by omega) lj
  have := near_lt h lj
  omega

theorem tri_row (lj : deg A j = 22) : row A j = 2 := by
  have := tri_low h m lj
  have := low_row lj
  omega

theorem tri_max (x : V) : near A 23 x ≤ 2 := by
  have b := near_le h (cap h) x
  have c := cap h x
  unfold loss at b
  by_contra! bad
  have eq {j : V} (lj : deg A j = 22) := contact_every h x (show near A 23 x = mass A 23 from by omega) lj
  have each {a b : V} (aa : a ∈ low A) (bb : b ∈ low A) (ne : a ≠ b) :
      A a b = 1 := by
    have := tri_low h m (mem_low.mp aa)
    exact all_other h (mem_low.mp aa) (by omega) (mem_low.mp bb) ne
  have u := low_card h
  obtain ⟨a,d,e,ad,ae,de,r⟩ := card_eq_three.mp (show (low A).card = 3 by omega)
  have la : a ∈ low A := by rw [r];simp
  have ld : d ∈ low A := by rw [r];simp
  have le : e ∈ low A := by rw [r];simp
  exact no_four h (eq (mem_low.mp la)) (eq (mem_low.mp ld)) (eq (mem_low.mp le))
    (each la ld ad) (each la le ae) (each ld le de)

theorem tri_tight (hi : deg A i = 23) (lj : deg A j = 22) (e : A i j = 1) :
    D A i j = 0 := by
  have := tri_row h m lj
  have := tri_max h m i
  have := high_row hi
  have := mixed_red h hi lj e
  have := dn h i j
  omega

theorem tri_miss : ∃ i, near A 23 i = 0 := by
  by_contra! no
  have p (i : V) : near A 23 i * near A 23 i = 3*near A 23 i-2 := by
    have := near_nonneg h i
    have := tri_max h m i
    have := no i
    rcases show near A 23 i = 1 ∨ near A 23 i = 2 from by omega with e|e <;> rw [e] <;> decide
  have q (j : V) (hj : j ∈ low A) : 32 ≤ ∑ i, A j i * near A 23 i := by
    have lj := mem_low.mp hj
    have := tri_low h m lj
    rw [near_full h lj (by omega)]
    have := lowD_le h j
    have := tri_row h m lj
    omega
  have z := sum_le_sum q
  rw [sum_const, nsmul_eq_mul, low_card h, ← low_square h, sum_congr rfl (fun i _ => p i),
    sum_sub_distrib, ← mul_sum, total_near h, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at z
  omega

theorem tri_high (cnt : near A 23 i ≤ 1) : deg A i = 23 := by
  rcases levels h i with li|hi
  · have := tri_low h m li
    omega
  exact hi

theorem tri_free (lj : deg A j = 22) (lx : deg A x = 22) : D A j x = 0 := by
  obtain ⟨i,c⟩ := tri_miss h m
  have hi := tri_high h m (i:=i) (by omega)
  have p := no_low h c lj
  have r := walk_union h (x:=x) (j:=i) (by intro e; rw [e] at lx; omega) (no_low h c lx) j
  have q := walk_mixed h hi lj
  rw [p, dsymm h i j] at q
  have := tri_low h m lj
  have := tri_row h m lj
  have := walk_nn h i j
  have := dn h j x
  omega

theorem tri_dot (lj : deg A j = 22) : ∑ i, A j i * near A 23 i = 34 := by
  have := tri_low h m lj
  rw [near_full h lj (by omega),lowD_zero j (fun _ => tri_free h m lj),m]
  norm_num

theorem tri_square : ∑ i, near A 23 i * (near A 23 i-1) = 36 := by
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, total_near h, low_square h, sum_congr rfl (fun j hj => tri_dot h m (mem_low.mp hj)),
    sum_const, nsmul_eq_mul, low_card h,m]
  norm_num

theorem tri_receiver (lj : deg A j = 22) (p : 0 < D A j x) :
    deg A x = 23 ∧ A j x = 0 := by
  rcases levels h x with lx|hx
  · have := tri_free h m lj lx
    omega
  refine ⟨hx, ?_⟩
  rcases h.binary j x with e|e
  · exact e
  have z := tri_tight h m hx lj (flip h e)
  rw [dsymm h] at z
  omega

end LeapsInBounds.Proofs.BookRamsey720
