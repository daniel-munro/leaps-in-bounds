module

public import LeapsInBounds.Proofs.BookRamsey720.Triangle

@[expose] public section

/-!
# Excluding three low vertices by counting common neighbours of slack recipients
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j x : V}

variable (h : Avoiding 6 19 A) (m : mass A 23 = 3)
include h m

open LeapsInBounds.Proofs.BookRamseyRow4

theorem tri_isolated (lj : deg A j = 22) (zero : near A 23 i = 0) (p : 0 < D A j x)
    (ne : i ≠ x) : A x i = 1 := by
  have hi := tri_high h m (i:=i) (by omega)
  rcases h.binary i x with e|e
  · have r := walk_union h ne.symm e j
    have b := walk_mixed h hi lj
    rw [no_low h zero lj, dsymm h i j] at b
    have := walk_nn h i j
    have := tri_low h m lj
    have := tri_row h m lj
    omega
  exact flip h e

theorem tri_single (lj : deg A j = 22) (one : near A 23 i = 1) (e : A j i = 1)
    (p : 0 < D A j x) : A x i = 0 := by
  have hi := tri_high h m (i:=i) (by omega)
  have a := walk_le h i j
  have b := walk_mixed h hi lj
  rw [flip h e] at b
  have := dn h i j
  have := high_row hi
  have := tri_low h m lj
  rcases h.binary i x with eq|eq
  · exact flip h eq
  have := walk_single h eq j
  omega

private theorem single_recipient (lj : deg A j = 22) (p : D A j x = 2) : False := by
  have q := exact_walk h (p.trans (tri_row h m lj).symm)
  have us (i : V) (ci : near A 23 i ≤ 1) (b : A j i = 0) (ne : i ≠ x) : A x i = 1 := by
    have hi := tri_high h m ci
    have g := walk_mixed h hi lj
    rw [flip h b, q, p] at g
    have d : D A i j = 0 := by
      have r := sum_pair (f:=D A j) (fun y _ => dn h j y) (mem_univ i) (mem_univ x) ne
      change D A j i + D A j x ≤ row A j at r
      rw [dsymm h i j]
      have := dn h j i
      have := tri_row h m lj
      omega
    have := tri_low h m lj
    have := walk_nn h i j
    have := bit h x i
    have := h.symm x i
    omega
  have pt (i : V) :
      2 - near A 23 i * (near A 23 i-1) - 4*A j i + 2*(A j i * near A 23 i) ≤
      2*A x i + (if i=x then 2 else 0) := by
    have ns := near_nonneg h i
    have nl := tri_max h m i
    have nn := nonneg h x i
    have b := h.binary j i
    have cases : near A 23 i = 0 ∨ near A 23 i = 1 ∨ near A 23 i = 2 := by omega
    by_cases eq : i = x
    · rw [ite_eq_left eq]
      rcases cases with e|e|e <;> rw [e] <;> omega
    rw [ite_eq_right eq]
    rcases b with d|d
    · by_cases l : near A 23 i ≤ 1
      · rw [us i l d eq, d]
        linarith only [quad_ge (near A 23 i) 0]
      rw [show near A 23 i = 2 by omega,d]
      omega
    rcases cases with e|e|e <;> rw [d,e] <;> omega
  have s := sum_le_sum (s:=univ) fun i _ => pt i
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true, tri_square h m, tri_dot h m lj,
    show (∑ i, A j i) = deg A j from rfl, show (∑ i, A x i) = deg A x from rfl] at s
  have := cap h x
  omega

private theorem double_recipient {y : V} (lj : deg A j = 22)
    (ne : x ≠ y) (p : D A j x = 1) (q : D A j y = 1) : False := by
  have c (v : V) (b : D A j v = 1) : ∑ i, A j i * A v i = 10 := by
    obtain ⟨hv,e⟩ := tri_receiver h m lj (show 0 < D A j v by omega)
    have jv : j ≠ v := by intro r; rw [r] at lj; omega
    change cX A j v = 10
    rw [← common_eq_cX h, blue jv e, lj, hv, b]
    norm_num
  have xp : 0 < D A j x := by omega
  have yp : 0 < D A j y := by omega
  have pt (i : V) :
      2 * (A j i * A x i) + 2 * (A j i * A y i) + 2 * A j i -
      2 * (A j i * near A 23 i) + near A 23 i * (near A 23 i - 1) - 2 * near A 23 i + 2 ≤
      2 * (A x i * A y i) + (if i=x then 2 else 0) + (if i=y then 2 else 0) := by
    have a := near_nonneg h i
    have b := tri_max h m i
    have g : 0 ≤ A x i * A y i := mul_nonneg (nonneg h _ _) (nonneg h _ _)
    have z : A x i + A y i - 1 ≤ A x i * A y i := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (bit h x i)) (sub_nonneg.mpr (bit h y i))]
    have e1 : (0:ℤ) ≤ (if i=x then 2 else 0) := by split <;> decide
    have e2 : (0:ℤ) ≤ (if i=y then 2 else 0) := by split <;> decide
    rcases show near A 23 i = 0 ∨ near A 23 i = 1 ∨ near A 23 i = 2 by omega with t|t|t
    · rw [t, flip h (no_low h t lj)]
      by_cases ix : i=x
      · rw [ite_eq_left ix]; nlinarith only [g,e2]
      by_cases iy : i=y
      · rw [ite_eq_left iy]; nlinarith only [g,e1]
      rw [tri_isolated h m lj t xp ix, tri_isolated h m lj t yp iy]
      linarith only [e1,e2]
    · rcases h.binary j i with d|d
      · rw [t,d]; linarith only [g,e1,e2]
      rw [t, tri_single h m lj t d xp, tri_single h m lj t d yp, d]
      linarith only [e1,e2]
    rcases h.binary j i with d|d <;> rw [d,t] <;> linarith only [g,z,e1,e2]
  have xy : (∑ i, A x i * A y i) ≤ 12 := by
    change cX A x y ≤ 12
    rw [← common_eq_cX h]
    exact small_common h ne
  have s := sum_le_sum (s:=univ) fun i _ => pt i
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true, tri_square h m, tri_dot h m lj, total_near h,
    m, c x p, c y q, show (∑ i, A j i) = deg A j from rfl] at s
  norm_num at s
  linarith only [s,xy,lj]

theorem three : False := by
  have t := low_card h
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (low A).card by omega)
  have lj := mem_low.mp hj
  rcases two_units (dn h j) (tri_row h m lj) with ⟨x,p⟩|⟨x,y,ne,p,q⟩
  · exact single_recipient h m lj p
  exact double_recipient h m lj ne p q

end LeapsInBounds.Proofs.BookRamsey720
