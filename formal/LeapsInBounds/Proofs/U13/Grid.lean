module

public import LeapsInBounds.Proofs.U13.Classes
import Mathlib.Geometry.Euclidean.Basic

namespace LeapsInBounds.Proofs.U13
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10
open Classical

public theorem full_grid {s : Finset Plane} {o : Plane} {a b : Finset Plane}
    (h : Good s o) (split : Split s o a b) (hd : 6 ≤ (doubles s o).card) :
    Grid s o a b := by
  let d := doubles s o
  have contacts (x : d) : (near x.val a).Nonempty ∧ (near x.val b).Nonempty := by
    obtain ⟨ha,hb⟩ := split.mixed x.val x.property
    exact ⟨card_pos.mp (by omega),card_pos.mp (by omega)⟩
  let row (x : d) : Plane := (contacts x).1.choose
  let col (x : d) : Plane := (contacts x).2.choose
  have row_spec (x : d) : row x ∈ a ∧ dist x.val (row x) = 1 :=
    mem_near.mp (contacts x).1.choose_spec
  have col_spec (x : d) : col x ∈ b ∧ dist x.val (col x) = 1 :=
    mem_near.mp (contacts x).2.choose_spec
  let f (x : d) := (row x,col x)
  have ext_ne (x : d) : x.val ≠ o := (mem_outside.mp (mem_doubles.mp x.property).1).1.1
  have inj : Function.Injective f := by
    intro x y he
    have hr : row x = row y := congrArg Prod.fst he
    have hc : col x = col y := congrArg Prod.snd he
    have hrn : row x ∈ near o s := split.part ▸ mem_union_left b (row_spec x).1
    have hcn : col x ∈ near o s := split.part ▸ mem_union_right a (col_spec x).1
    have hrc : row x ≠ col x := fun e => disjoint_left.mp split.apart
      (row_spec x).1 (e.symm ▸ (col_spec x).1)
    have yr : dist y.val (row x) = 1 := by rw [hr]; exact (row_spec y).2
    have yc : dist y.val (col x) = 1 := by rw [hc]; exact (col_spec y).2
    rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hrc
      (ext_ne x).symm (mem_near.mp hrn).2 (row_spec x).2 yr
      (mem_near.mp hcn).2 (col_spec x).2 yc with e | e
    · exact False.elim (ext_ne y e)
    · exact Subtype.ext e.symm
  let occupied := (univ : Finset d).image f
  have sub : occupied ⊆ a ×ˢ b := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨(row_spec x).1,(col_spec x).1⟩
  have count : occupied.card = d.card := by
    simp [occupied,card_image_of_injective _ inj]
  have capacity := card_le_card sub
  rw [count,card_product] at capacity
  have total : a.card + b.card = 5 := by
    rw [← card_union_of_disjoint split.apart,split.part,h.five]
  have order := split.order
  change 6 ≤ d.card at hd
  have small : b.card ≤ 2 := by omega
  have sizes : a.card = 3 ∧ b.card = 2 := by
    rcases (show b.card = 0 ∨ b.card = 1 ∨ b.card = 2 by omega) with hb | hb | hb
    · rw [hb,Nat.mul_zero] at capacity; omega
    · rw [hb,Nat.mul_one] at capacity; omega
    · exact ⟨by omega,hb⟩
  have six : d.card = 6 := by rw [sizes.1,sizes.2] at capacity; omega
  have full : occupied = a ×ˢ b := eq_of_subset_of_card_le sub (by
    rw [card_product,count,sizes.1,sizes.2,six])
  refine ⟨split,sizes.1,sizes.2,six,?_⟩
  intro u hu v hv
  have hit : (u,v) ∈ occupied := by rw [full]; exact mem_product.mpr ⟨hu,hv⟩
  obtain ⟨x,_,hx⟩ := mem_image.mp hit
  have hr : row x = u := congrArg Prod.fst hx
  have hc : col x = v := congrArg Prod.snd hx
  exact ⟨x.val,x.property,hr ▸ (row_spec x).2,hc ▸ (col_spec x).2⟩

end LeapsInBounds.Proofs.U13
