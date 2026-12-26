module

public import LeapsInBounds.Proofs.BookRamsey520.Base

@[expose] public section

/-!
# Possible deficits on red edges
-/

namespace LeapsInBounds.Proofs.BookRamsey520

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 50
variable {A : V → V → ℤ}


variable (h : Avoiding 4 19 A)
include h

theorem red_codeg {x y : V} (a : A x y = 1) : common A x y = 4 - D A x y :=
  red_common h x y a

theorem noK4 {x y u v : V} (a : A x y = 1) (u1 : u ∈ redCommon A x y)
    (v1 : v ∈ redCommon A x y) : A u v = 0 := by
  obtain ⟨xu,yu⟩ := mem_redCommon.mp u1
  obtain ⟨xv,yv⟩ := mem_redCommon.mp v1
  rcases h.binary u v with e|e
  · exact e
  · have k := k4_sum h a xu xv yu yv e
    norm_num [regular h] at k

theorem D2_false {x y : V} (a : A x y = 1) (d : D A x y = 2) : False := by
  have card := card_redCommon h x y
  rw [red_codeg h a,d] at card
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < (redCommon A x y).card by omega)
  obtain ⟨xu,yu⟩ := mem_redCommon.mp hu
  obtain ⟨xv,yv⟩ := mem_redCommon.mp hv
  have v := two_page_bound 20 h a xu xv yu yv (noK4 h a hu hv) ne
  rw [regular h,regular h,red_codeg h a,d] at v
  linarith [h.red_cap _ _ xu,h.red_cap _ _ xv]

theorem near_mass {x y w : V} (d : D A x y = 3) (wy : A w y = 1) :
    3 ≤ ∑ z, A x z * D A w z := by
  rw [commute h]
  have b := single_le_sum (f:=fun z => A w z * D A x z) (fun z (_ : z ∈ univ) =>
    mul_nonneg (by have := h.binary w z; omega) (Dnn h x z)) (mem_univ y)
  simpa only [wy, d, one_mul] using b

theorem D3_false {x y : V} (a : A x y = 1) (d : D A x y = 3) : False := by
  have card := card_redCommon h x y
  rw [red_codeg h a,d] at card
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (redCommon A x y).card = 1 by omega)
  have wi : w ∈ redCommon A x y := by simp [hw]
  obtain ⟨xw,yw⟩ := mem_redCommon.mp wi
  have bw : (∑ z, (A x z * D A w z + A y z * D A w z)) ≤ ∑ z, D A w z := by
    apply sum_le_sum; intro z _
    by_cases zw : z = w
    · simp [zw,D0 h]
    have miss : z ∉ redCommon A x y := by simp [hw,zw]
    rw [mem_redCommon] at miss
    rw [← add_mul]
    apply mul_le_of_le_one_left (Dnn h w z)
    have bx := h.binary x z
    have by' := h.binary y z
    omega
  rw [sum_add_distrib,Drow h w] at bw
  have wy : A w y = 1 := by rw [h.symm, yw]
  have wx : A w x = 1 := by rw [h.symm, xw]
  have d' : D A y x = 3 := by rw [Dsym h, d]
  linarith only [bw, near_mass h d wy, near_mass h d' wx]

theorem allowed {x y : V} (a : A x y = 1) :
    D A x y = 0 ∨ D A x y = 1 ∨ D A x y = 4 := by
  have nn := Dnn h x y
  have le := Dle h x y
  have e : D A x y ≠ 2 := fun d => D2_false h a d
  have f : D A x y ≠ 3 := fun d => D3_false h a d
  omega

theorem swap {x y z t : V} (d : D A x y = 4) (dt : 0 < D A z t) : A x z = A y t := by
  have e := commute h y z
  have dy : D A y x = 4 := by rw [Dsym h,d]
  rw [Dsingle h dy, h.symm z x] at e
  have nn (j : V) : 0 ≤ A y j * D A z j :=
    mul_nonneg (by have := h.binary y j; omega) (Dnn h z j)
  have up (j : V) : 0 ≤ D A z j - A y j * D A z j :=
    sub_nonneg.mpr (mul_le_of_le_one_left (Dnn h z j) (by have := h.binary y j; omega))
  rcases h.binary x z with z0|z1
  · have u := single_le_sum (f:=fun j => A y j * D A z j) (fun j (_:j ∈ univ) => nn j) (mem_univ t)
    rw [e,z0] at u
    rcases h.binary y t with t0|t1
    · rw [z0,t0]
    · rw [t1] at u; linarith
  · have u := single_le_sum (f:=fun j => D A z j - A y j * D A z j)
      (fun j (_:j ∈ univ) => up j) (mem_univ t)
    rw [sum_sub_distrib,e,Drow h,z1] at u
    rcases h.binary y t with t0|t1
    · rw [t0] at u; linarith
    · rw [t1,z1]

theorem disjoint_pages {x y : V} (a : A x y = 1) (d : D A x y = 4) (z : V) :
    A x z + A y z ≤ 1 := by
  have card := card_redCommon h x y
  rw [red_codeg h a,d] at card
  have em := card_eq_zero.mp (show (redCommon A x y).card = 0 by omega)
  have miss : z ∉ redCommon A x y := by simp [em]
  rw [mem_redCommon] at miss
  have bx := h.binary x z
  have by' := h.binary y z
  omega

end LeapsInBounds.Proofs.BookRamsey520
