module

public import LeapsInBounds.Proofs.BookRamsey518.Root

@[expose] public section

/-!
# The cost of the branches from a local vertex
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


def away (A : V → V → ℤ) (o x z : V) : ℤ := if z=x then 0 else cost A o z
def branch (A : V → V → ℤ) (o x y : V) : ℤ :=
  cost A o y + ∑ z ∈ redCommon A o y, away A o x z
def bad (i : ℤ) : ℤ := if 0 < i then 1 else 0

variable (h : Avoiding 4 17 A)
include h
theorem b_card {o x : V} (_ox : A o x = 1) :
    ((redCommon A o x).card:ℤ) = 4 - b A o x := by
  rw [card_redCommon h,b]; ring

theorem side_congr {o x : V} {f : V → ℤ} :
    (∑ y ∈ redCommon A o x, ∑ z ∈ redCommon A o y, f z) =
    ∑ z ∈ redNeighbors A o, ways A o x z * f z := by
  simp_rw [local_sum h o _ f]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by rw [← sum_mul]; rfl

section
variable {o : V} (hk : deg A o = 18) (hm : ∀ v, deg A v ≤ deg A o) (cl : clear A o)
include hk hm cl

omit cl hm in
theorem budget72 : (∑ x ∈ redNeighbors A o, cost A o x) ≤ 72 := by
  have t := budget h (Or.inl hk)
  simpa [hk] using t

theorem total_branch {x : V} (ox : A o x = 1) :
    cost A o x + (∑ y ∈ redCommon A o x, branch A o x y) ≤ 72 := by
  have id : (∑ y ∈ redCommon A o x, cost A o y) =
      ∑ y ∈ redCommon A o x, away A o x y := by
    exact sum_congr rfl fun y hy => by
      have ne := (red_ne h (mem_redCommon.mp hy).2).symm
      simp [away,ne]
  have bound (z : V) (hz : z ∈ redNeighbors A o) :
      A x z * away A o x z + ways A o x z * away A o x z ≤
      cost A o z - if z=x then cost A o x else 0 := by
    by_cases e : z=x
    · subst z; simp [away]
    have oz := mem_redNeighbors.mp hz
    rw [← add_mul,away,ite_eq_right e,ite_eq_right e,sub_zero]
    exact mul_le_of_le_one_left (prices h hm oz).1 (ways_limit h hk.ge ox (cl _ ox) oz (Ne.symm e))
  have t := sum_le_sum (s:=redNeighbors A o) fun z hz => bound z hz
  rw [sum_add_distrib,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_redNeighbors.mpr ox)] at t
  unfold branch
  rw [sum_add_distrib,id,side_congr h,local_sum h]
  linarith only [budget72 h hk,t]

omit cl hk in
theorem branch_floor {x y : V} (_hy : y ∈ redCommon A o x) :
    cost A o y ≤ branch A o x y := by
  unfold branch
  apply le_add_of_nonneg_right
  refine sum_nonneg fun z hz => ?_
  unfold away; split_ifs
  · exact le_rfl
  · exact (prices h hm (mem_redCommon.mp hz).1).1

omit cl hk in
theorem away_lb {x y : V} (ox : A o x = 1) (hy : y ∈ redCommon A o x) :
    cost A o y + 5*(side A o y - b A o x) ≤ branch A o x y := by
  have pt (z : V) (hz : z ∈ redCommon A o y) :
      5*(b A o z - (if z=x then b A o x else 0)) ≤ away A o x z := by
    by_cases e : z=x
    · subst z; simp [away]
    simpa [away,e] using (prices h hm (mem_redCommon.mp hz).1).2.2
  have t := sum_le_sum (s:=redCommon A o y) fun z hz => pt z hz
  rw [← mul_sum,sum_sub_distrib,sum_ite_eq',ite_eq_left
    (mem_redCommon.mpr ⟨ox,rev h (mem_redCommon.mp hy).2⟩)] at t
  exact add_le_add_right t _

omit hm in
theorem three_loss {x : V} (ox : A o x = 1) (dx : b A o x = 1) :
    2*side A o x ≤ 3*loss A o x := by
  have c : (redCommon A o x).card = 3 := by have := b_card h ox; omega
  obtain ⟨u,v,w,uv,uw,vw,eq⟩ := card_eq_three.mp c
  have hu : u ∈ redCommon A o x := by simp [eq]
  have hv : v ∈ redCommon A o x := by simp [eq]
  have hw : w ∈ redCommon A o x := by simp [eq]
  unfold side; rw [eq,sum_insert (by simp [uv,uw]),sum_insert (by simp [vw]),sum_singleton]
  linarith only [hk,dx,nb_cap h ox (cl x ox) hu hv uv,nb_cap h ox (cl x ox) hu hw uw,
    nb_cap h ox (cl x ox) hv hw vw]

theorem costly_neighbor {x y : V} (ox : A o x = 1) (dx : b A o x = 1)
    (hy : y ∈ redCommon A o x) (d : 0 < b A o y) : 17 ≤ branch A o x y := by
  refine le_trans ?_ (branch_floor h hm hy)
  obtain ⟨oy,xy⟩ := mem_redCommon.mp hy
  have v := nb_one h oy (cl y oy) (y:=x)
  have hx : x ∈ redCommon A o y := mem_redCommon.mpr ⟨ox,rev h xy⟩
  have a (z : b A o y ≤ 2) := v z hx
  have hp := (range_b h oy).2
  have nn : 0 ≤ loss A o y := sub_nonneg.mpr (hm y)
  unfold cost fee
  interval_cases b A o y <;> simp [hk,dx] at a <;> linarith

theorem full_neighbor {x y : V} (ox : A o x = 1) (dx : b A o x = 1)
    (hy : y ∈ redCommon A o x) (d : b A o y = 0) (sm : side A o x ≤ 3) :
    30-5*side A o x ≤ branch A o x y := by
  obtain ⟨oy,xy⟩ := mem_redCommon.mp hy
  have r : restricted A o x := .inr (by unfold b at dx; omega)
  have t := tree h hk.ge ox oy r xy (cl x ox) (cl y oy)
  have pos : 1 ≤ loss A o y := by
    by_contra! bad
    have p (z : V) (hz : z ∈ redCommon A o y) :
        b A o z ≤ if z=x then b A o x else 0 := by
      split_ifs with e
      · rw [e]
      · have hx : x ∈ redCommon A o y := mem_redCommon.mpr ⟨ox,rev h xy⟩
        have m := nb_cap h oy (cl y oy) hz hx e
        omega
    have u := sum_le_sum (s:=redCommon A o y) fun z hz => p z hz
    rw [sum_ite_eq',ite_eq_left (mem_redCommon.mpr ⟨ox,rev h xy⟩)] at u
    unfold side at *
    omega
  linarith only [t,dx,d,hk,pos,(prices h hm oy).2.1,away_lb h hm ox hy]
end

end LeapsInBounds.Proofs.BookRamsey518
