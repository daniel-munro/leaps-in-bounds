module

public import LeapsInBounds.Proofs.BookRamsey614.Contacts

@[expose] public section

/-!
# Rectangles in the neighbourhood
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o x y u v w : V}

def co (A : Graph) (o x y : V) := (N A o).filter fun z => A x z = 1 ∧ A y z = 1

@[simp] theorem mem_co : u ∈ co A o x y ↔ u ∈ N A o ∧ A x u = 1 ∧ A y u = 1 :=
  mem_filter

structure Square (A : Graph) (o x y u v : V) : Prop where
  first : x ∈ N A o
  second : y ∈ N A o
  apart : x ≠ y
  left : u ∈ co A o x y
  right : v ∈ co A o x y
  diff : u ≠ v

variable (h : Root A o)
include h

theorem Root.room (s : Finset V) (sub : s ⊆ N A o) :
    (∑ x ∈ s, loss A x) ≤ load A o :=
  sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => h.small x)

theorem Root.sparse (s : Finset V) (sub : s ⊆ N A o) :
    (∑ x ∈ s, loss A x) ≤ 4 ∨ (∑ x ∈ s, loss A x) ≤ (s.card:ℤ)+1 := by
  rcases h.choice with c|c
  · exact Or.inl ((h.room s sub).trans c.1)
  right
  have t : (∑ x ∈ s, loss A x) ≤ ∑ x ∈ s, (1 + excess A x) :=
    sum_le_sum fun x _ => by unfold excess; omega
  have u : (∑ x ∈ s, excess A x) ≤ 1 :=
    le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_left _ _)) c.1
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at t
  omega

theorem Root.independent (a : x ∈ N A o) (b : y ∈ N A o) (c : u ∈ N A o)
    (f : A x u = 1) (g : A y u = 1) : A x y = 0 := by
  rcases h.ok.binary x y with t|t
  · exact t
  have up := CutTheory.k4_sum h.ok (mem_N.mp a) (mem_N.mp b) (mem_N.mp c) t f g
  have xy := red_ne h.ok t
  have xu := red_ne h.ok f
  have yu := red_ne h.ok g
  have sub : ({x,y,u} : Finset V) ⊆ N A o := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨a,b,c⟩
  have r := h.sparse _ sub
  simp [xy,xu,yu] at r
  have ho := h.ho
  unfold loss at r ho
  omega

theorem Root.two (c : Square A o x y u v) :
    2 * (D A o x + D A o y + D A o u + D A o v) ≤
      loss A x + loss A y + loss A u + loss A v := by
  obtain ⟨hx,hy,xy,p,q,uv⟩ := c
  obtain ⟨hu,xu1,yu1⟩ := mem_co.mp p
  have xu := red_ne h.ok xu1
  have ux1 := (h.ok.symm u x).trans xu1
  have yu := red_ne h.ok yu1
  have uy1 := (h.ok.symm u y).trans yu1
  obtain ⟨hv,xv1,yv1⟩ := mem_co.mp q
  have xv := red_ne h.ok xv1
  have vx1 := (h.ok.symm v x).trans xv1
  have yv := red_ne h.ok yv1
  have vy1 := (h.ok.symm v y).trans yv1
  have xy0 := h.independent hx hy hu xu1 yu1
  have yx0 := (h.ok.symm y x).trans xy0
  have uv0 := h.independent hu hv hx ux1 vx1
  have vu0 := (h.ok.symm v u).trans uv0
  have sub : ({x,y,u,v} : Finset V) ⊆ N A o := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,hy,hu,hv⟩
  have t := h.contacts _ sub
  simp [Nineteen.cdeg,h.ok.loopless,xy,xu,xv,yu,yv,uv,
    xy0,yx0,xu1,ux1,xv1,vx1,yu1,uy1,yv1,vy1,uv0,vu0] at t
  omega

theorem Root.three (c : Square A o x y u v)
    (r : w ∈ co A o x y) (uw : u ≠ w) (vw : v ≠ w) :
    3 + 2 * (D A o x + D A o y + D A o u + D A o v + D A o w) ≤
      loss A x + loss A y := by
  obtain ⟨hx,hy,xy,p,q,uv⟩ := c
  obtain ⟨hu,xu1,yu1⟩ := mem_co.mp p
  have xu := red_ne h.ok xu1
  have ux1 := (h.ok.symm u x).trans xu1
  have yu := red_ne h.ok yu1
  have uy1 := (h.ok.symm u y).trans yu1
  obtain ⟨hv,xv1,yv1⟩ := mem_co.mp q
  have xv := red_ne h.ok xv1
  have vx1 := (h.ok.symm v x).trans xv1
  have yv := red_ne h.ok yv1
  have vy1 := (h.ok.symm v y).trans yv1
  obtain ⟨hw,xw1,yw1⟩ := mem_co.mp r
  have xw := red_ne h.ok xw1
  have wx1 := (h.ok.symm w x).trans xw1
  have yw := red_ne h.ok yw1
  have wy1 := (h.ok.symm w y).trans yw1
  have xy0 := h.independent hx hy hu xu1 yu1
  have yx0 := (h.ok.symm y x).trans xy0
  have uv0 := h.independent hu hv hx ux1 vx1
  have vu0 := (h.ok.symm v u).trans uv0
  have uw0 := h.independent hu hw hx ux1 wx1
  have wu0 := (h.ok.symm w u).trans uw0
  have vw0 := h.independent hv hw hx vx1 wx1
  have wv0 := (h.ok.symm w v).trans vw0
  have sub : ({x,y,u,v,w} : Finset V) ⊆ N A o := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,hy,hu,hv,hw⟩
  have t := h.contacts _ sub
  simp [Nineteen.cdeg,h.ok.loopless,xy,xu,xv,xw,yu,yv,yw,uv,uw,vw,
    xy0,yx0,xu1,ux1,xv1,vx1,xw1,wx1,yu1,uy1,yv1,vy1,yw1,wy1,uv0,vu0,uw0,wu0,vw0,wv0] at t
  omega
end LeapsInBounds.Proofs.BookRamsey614
