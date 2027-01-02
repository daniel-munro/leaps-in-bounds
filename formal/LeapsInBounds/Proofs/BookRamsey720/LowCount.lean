module

public import LeapsInBounds.Proofs.BookRamsey720.Clique

@[expose] public section

/-!
# Counting neighbours of degree 22
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j : V}

variable (h : Avoiding 6 19 A)
include h

theorem inside_lower : mass A 23 * (mass A 23 - 1) ≤ 2 * inside A := by
  have p (x : V) (hx : x ∈ low A) : mass A 23 - 1 ≤ 2*near A 23 x := by
    have := low_row (mem_low.mp hx)
    have := rn h x
    omega
  have z := sum_le_sum p
  rw [sum_const, nsmul_eq_mul, low_card h, ← mul_sum] at z
  exact z

/-- A low vertex cannot have zero total slack unless it is the only one. -/
theorem strict_low (m : 1 < mass A 23) (lj : deg A j = 22) :
    mass A 23 + 1 ≤ 2*near A 23 j := by
  obtain ⟨t,et⟩ := mass_odd h
  by_contra! bad
  have r := low_row lj
  have := rn h j
  have z : row A j = 0 := by omega
  have pt (x : V) (hx : x ∈ high A) : mass A 23 - 1 + 2*A j x ≤ 2*near A 23 x := by
    have hi := mem_high.mp hx
    have b := mixed h hi lj
    rw [h.symm x j] at b
    have := high_row hi
    omega
  have c := sum_le_sum pt
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, high_card h, ← mul_sum, ← mul_sum,
    high_count h, high_near_sum h, lj] at c
  linarith only [r, z, c, inside_lower h, m]

theorem inside_min (m : 1 < mass A 23) : mass A 23 * (mass A 23 + 1) ≤ 2*inside A := by
  have x := sum_le_sum (s:=low A) fun _ hi => strict_low h m (mem_low.mp hi)
  rw [sum_const, nsmul_eq_mul, low_card h, ← mul_sum] at x
  exact x

theorem low_second : (∑ i, near A 23 i * (near A 23 i - 1)) ≤
    10*mass A 23*(mass A 23-1) - 4*inside A := by
  have r := second_bound (low A) h
  simp only [low_contacts h, low_card h] at r
  refine r.trans (le_of_eq ?_)
  have e (x : V) (hx : x ∈ low A) :
      (2*deg A x-34)*(mass A 23-1)+(40-2*deg A x)*near A 23 x =
      10*(mass A 23-1)-4*near A 23 x := by rw [mem_low.mp hx];ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_const, nsmul_eq_mul, low_card h, ← mul_sum, inside]
  ring

/-- Integer tangents for the high and low degree classes, separately. -/
theorem balance (a b : ℤ) :
    2*a*inside A - mass A 23*(a*(a+1)) +
      (2*b*(22*mass A 23-inside A) - (55-mass A 23)*(b*(b+1))) ≤
    10*mass A 23*(mass A 23-1) - 4*inside A := by
  have p := sum_le_sum (s:=low A) fun i _ => BookRamseyRow4.quad_ge (near A 23 i) a
  have q := sum_le_sum (s:=high A) fun i _ => BookRamseyRow4.quad_ge (near A 23 i) b
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, low_card h] at p
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, high_card h, high_near_sum h] at q
  have z := add_le_add p q
  rw [sum_split h] at z
  exact z.trans (low_second h)

theorem seven (m : mass A 23 = 7) (t : inside A = 28) : False := by
  have ll (j : V) (lj : deg A j = 22) : near A 23 j = 4 := by
    have nn (x : V) (hx : x ∈ low A) : 0 ≤ near A 23 x - 4 := by
      have := strict_low h (by omega) (mem_low.mp hx)
      omega
    have eq : ∑ x ∈ low A, (near A 23 x - 4) = 0 := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, low_card h, m, ← inside, t]
      norm_num
    exact sub_eq_zero.mp (sum_eq_of_nonneg _ nn eq (mem_low.mpr lj))
  have pt (x : V) (hx : x ∈ high A) : 3 ≤ near A 23 x := by
    have hi := mem_high.mp hx
    have := rn h x
    have := high_row hi
    obtain ⟨j,hj,e⟩ := low_hit h (i:=x) (by omega)
    have lj := mem_low.mp hj
    have := low_row lj
    have := mixed_red h hi lj e
    have := dn h x j
    have := ll j lj
    omega
  have g := sum_le_sum pt
  rw [sum_const, nsmul_eq_mul, high_card h, high_near_sum h] at g
  omega

theorem mass_cases : mass A 23 = 1 ∨ mass A 23 = 3 ∨ (mass A 23 = 5 ∧ inside A = 16) := by
  have l : 0 ≤ mass A 23 := by rw [← low_card h]; positivity
  have u := small_mass h
  obtain ⟨n,e⟩ := mass_odd h
  obtain ⟨r,f⟩ := inside_even h
  by_cases a : mass A 23 ≤ 3
  · omega
  have lb := inside_min h (by omega)
  have c : mass A 23 = 5 ∨ mass A 23 = 7 ∨ mass A 23 = 9 ∨ mass A 23 = 11 := by omega
  rcases c with m|m|m|m
  · have g := balance h 3 1
    rw [m] at lb g
    omega
  · have g := balance h 4 2
    rw [m] at lb g
    exact (seven h m (by omega)).elim
  · have g := balance h 4 3
    rw [m] at lb g
    omega
  · have g := balance h 5 4
    rw [m] at lb g
    omega

end LeapsInBounds.Proofs.BookRamsey720
