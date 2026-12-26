module

public import LeapsInBounds.Proofs.BookRamsey520.Red

@[expose] public section

/-!
# Coverage by the three pages of a red edge with deficit one
-/

namespace LeapsInBounds.Proofs.BookRamsey520

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 50
variable {A : V → V → ℤ}


variable (h : Avoiding 4 19 A)
include h

theorem dot (x y : V) : (∑ z, A x z * A y z) = common A x y := by
  rw [codeg h,pair_eq h]

theorem covers {x y u v : V} (a : A x y = 1) (d : D A x y = 1)
    (hu : u ∈ redCommon A x y) (hv : v ∈ redCommon A x y) (ne : u ≠ v)
    {z : V} (xz : A x z = 0) (yz : A y z = 0) : 1 ≤ A u z + A v z := by
  let g (w : V) : ℤ :=
    1 - A x w - A y w + A x w*A y w +
      A x w*A u w + A x w*A v w + A y w*A u w + A y w*A v w -
      A u w - A v w + A u w*A v w - (if w = x then 1 else 0) - (if w = y then 1 else 0)
  obtain ⟨xu,yu⟩ := mem_redCommon.mp hu
  obtain ⟨xv,yv⟩ := mem_redCommon.mp hv
  have nxy := red_ne h a
  have nn (w : V) : 0 ≤ g w := by
    by_cases wx : w = x
    · subst w
      simp [g,h.loopless,h.symm y x,h.symm u x,h.symm v x,a,xu,xv,nxy]
    by_cases wy : w = y
    · subst w
      simp [g,h.loopless,h.symm u y,h.symm v y,a,yu,yv,nxy.symm]
    simp only [g, ite_eq_right wx, ite_eq_right wy]
    rcases h.binary x w with ex|ex <;> rcases h.binary y w with ey|ey <;>
      rcases h.binary u w with eu|eu <;> rcases h.binary v w with ev|ev <;>
      rw [ex,ey,eu,ev] <;> norm_num
  have zero : (∑ w, g w) ≤ 0 := by
    have blue := cap_blue 20 h ne (noK4 h a hu hv)
    norm_num [regular h] at blue
    simp only [g,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true,Arow h,dot h]
    norm_num
    linarith [d,red_codeg h a,h.red_cap _ _ xu,h.red_cap _ _ xv,h.red_cap _ _ yu,h.red_cap _ _ yv]
  have zx : z ≠ x := by
    intro e
    rw [e,h.symm y x,a] at yz; contradiction
  have zy : z ≠ y := by
    intro e
    rw [e,a] at xz; contradiction
  have b := (single_le_sum (f:=g) (fun w (_: w ∈ univ) => nn w) (mem_univ z)).trans zero
  simp only [g,xz,yz,ite_eq_right zx,ite_eq_right zy] at b
  linarith [mul_nonneg (show 0 ≤ A u z by have := h.binary u z; omega)
    (show 0 ≤ A v z by have := h.binary v z; omega)]

theorem hits {i j x y : V} (ij : A i j = 1) (dij : D A i j = 4)
    (xy : A x y = 1) (dxy : D A x y = 1) : A i x + A j x = 1 := by
  have b := disjoint_pages h ij dij x
  by_contra hn
  have xi : A x i = 0 := by
    rw [h.symm x i]
    have bi := h.binary i x; have bj := h.binary j x; omega
  have xj : A x j = 0 := by
    rw [h.symm x j]
    have bi := h.binary i x; have bj := h.binary j x; omega
  have yi : A y i = 0 := by
    rw [h.symm,← swap h (x:=j) (y:=i) (z:=x) (t:=y) (by rw [Dsym h,dij]) (by omega),h.symm,xj]
  have yj : A y j = 0 := by
    rw [h.symm,← swap h (z:=x) (t:=y) dij (by omega),h.symm,xi]
  have card := card_redCommon h x y
  rw [red_codeg h xy,dxy] at card
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (redCommon A x y).card by omega)
  have er : 1 < ((redCommon A x y).erase r).card := by rw [card_erase_of_mem hr]; omega
  obtain ⟨s,hs,t,ht,ne⟩ := one_lt_card.mp er
  obtain ⟨sr,hs⟩ := mem_erase.mp hs
  obtain ⟨tr,ht⟩ := mem_erase.mp ht
  have c (u v : V) (hu : u ∈ redCommon A x y) (hv : v ∈ redCommon A x y)
      (n : u ≠ v) : 1 ≤ A i u + A i v ∧ 1 ≤ A j u + A j v := by
    rw [h.symm i u,h.symm i v,h.symm j u,h.symm j v]
    exact ⟨covers h xy dxy hu hv n xi yi,covers h xy dxy hu hv n xj yj⟩
  obtain ⟨is,it⟩ := c s t hs ht ne
  obtain ⟨jr,js⟩ := c s r hs hr sr
  obtain ⟨qt,qr⟩ := c t r ht hr tr
  have br := disjoint_pages h ij dij r
  have bs := disjoint_pages h ij dij s
  have bt := disjoint_pages h ij dij t
  omega

end LeapsInBounds.Proofs.BookRamsey520
