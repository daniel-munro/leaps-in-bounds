module

public import LeapsInBounds.Proofs.BookRamsey518.Tree
public import LeapsInBounds.Proofs.BookRamsey518.Clique

@[expose] public section

/-!
# The case of maximum degree 19
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


theorem three_sub {C : Finset V} (n : 3 ≤ C.card) : ∃ i j k : V,
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ∈ C ∧ j ∈ C ∧ k ∈ C := by
  obtain ⟨s,hsub,cs⟩ := exists_subset_card_eq n
  obtain ⟨x,y,z,a,b,c,e⟩ := card_eq_three.mp cs
  subst s
  exact ⟨x,y,z,a,b,c,hsub (by simp),hsub (by simp),hsub (by simp)⟩

theorem three_le (C : Finset V) (f : V → ℤ) (nn : ∀ i ∈ C, 0 ≤ f i)
    {x y z : V} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    f x + f y + f z ≤ ∑ i ∈ C, f i := by
  have sub : ({x,y,z} : Finset V) ⊆ C := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with e|e|e <;> rw [e] <;> assumption
  have t := sum_le_sum_of_subset_of_nonneg sub (f:=f) (fun i hi _ => nn i hi)
  simpa [xy,xz,yz,add_assoc] using t

variable (h : Avoiding 4 17 A)
include h

theorem side_sum (o : V) :
    (∑ i ∈ redNeighbors A o, side A o i) ≤ 4*∑ i ∈ redNeighbors A o, b A o i := by
  unfold side
  rw [swap_row h,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have oi := mem_redNeighbors.mp hi
  exact mul_le_mul_of_nonneg_right (h.red_cap o i oi) (range_b h oi).1

theorem disj_side {o x y : V} (cl : clear A o) (ox : A o x = 1)
    (oy : A o y = 1) (xy : A x y = 1) :
    side A o x + side A o y ≤ ∑ z ∈ redNeighbors A o, b A o z := by
  unfold side
  rw [local_sum h,local_sum h,← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  have oz := mem_redNeighbors.mp hz
  rw [← add_mul]
  apply mul_le_of_le_one_left (range_b h oz).1
  rcases h.binary x z with e|e
  · have := h.binary y z; omega
  · have zero := cl _ ox y (mem_redCommon.mpr ⟨oy,xy⟩) z (mem_redCommon.mpr ⟨oz,e⟩)
    omega

section
variable {o : V} (hk : deg A o = 19) (hm : ∀ v, deg A v ≤ deg A o)
include hk hm

theorem ten {x : V} (ox : A o x = 1) : 10 ≤ cost A o x := by
  have p := prices h hm ox
  have non : 0 ≤ loss A o x := sub_nonneg.mpr (hm x)
  by_cases ax : loss A o x = 0
  · have dx : deg A x = 19 := by unfold loss at ax; omega
    have ql : 2 ≤ b A o x := by
      by_contra! small
      have card : 3 ≤ (redCommon A o x).card := by
        unfold b at small
        have := card_redCommon h o x; omega
      obtain ⟨y,z,w,yz,yw,zw,hy,hz,hw⟩ := three_sub card
      have clique (i j : V) (hi : i ∈ redCommon A o x) (hj : j ∈ redCommon A o x)
          (ne : i ≠ j) : A i j = 1 := by
        obtain ⟨oi,xi⟩ := mem_redCommon.mp hi
        obtain ⟨oj,xj⟩ := mem_redCommon.mp hj
        rcases h.binary i j with e|e
        · have m := BookRamsey520.two_page_bound 18 h ox oi oj xi xj e ne
          linarith [h.red_cap _ _ ox,h.red_cap _ _ oi,h.red_cap _ _ oj]
        · exact e
      obtain ⟨oy,xy⟩ := mem_redCommon.mp hy
      obtain ⟨oz,xz⟩ := mem_redCommon.mp hz
      obtain ⟨ow,xw⟩ := mem_redCommon.mp hw
      have k := k5_sum h ox oy oz ow xy xz xw (clique y z hy hz yz) (clique y w hy hw yw)
        (clique z w hz hw zw)
      norm_num at k
      have t := three_le (redNeighbors A o) (cost A o) (fun i hi => (prices h hm (mem_redNeighbors.mp hi)).1)
        (mem_redNeighbors.mpr oy) (mem_redNeighbors.mpr oz) (mem_redNeighbors.mpr ow) yz yw zw
      have f := budget h (Or.inr hk)
      rw [hk] at f; norm_num at f
      have u : 24 ≤ loss A o y + loss A o z + loss A o w := by unfold loss; omega
      linarith only [t,f,u,(prices h hm oy).2.1,(prices h hm oz).2.1,(prices h hm ow).2.1]
    linarith only [ql,p.2.2]
  · have := p.2.1; omega

theorem no_tri_19 : clear A o := by
  intro x ox y hy z hz
  rcases h.binary y z with b|b
  · exact b
  obtain ⟨oy,xy⟩ := mem_redCommon.mp hy
  obtain ⟨oz,xz⟩ := mem_redCommon.mp hz
  have k := BookRamsey520.k4_sum h ox oy oz xy xz b
  norm_num at k
  have extra (i : V) (hi : i ∈ redNeighbors A o) : 0 ≤ cost A o i - 10 :=
    sub_nonneg.mpr (ten h hk hm (mem_redNeighbors.mp hi))
  have t := three_le (redNeighbors A o) (fun i => cost A o i - 10) extra
    (mem_redNeighbors.mpr ox) (mem_redNeighbors.mpr oy) (mem_redNeighbors.mpr oz)
    (red_ne h xy) (red_ne h xz) (red_ne h b)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_redNeighbors h,hk] at t
  have f := budget h (Or.inr hk)
  rw [hk] at f; norm_num at f
  have u : 10 ≤ loss A o x + loss A o y + loss A o z := by unfold loss; omega
  linarith only [t,f,u,(prices h hm ox).2.1,(prices h hm oy).2.1,(prices h hm oz).2.1]

theorem out19 : False := by
  have cl := no_tri_19 h hk hm
  have p (x : V) (hx : x ∈ redNeighbors A o) : 11*b A o x ≤ 3*(cost A o x-10) := by
    have ox := mem_redNeighbors.mp hx
    have bound := nb_zero h ox (cl _ ox)
    obtain ⟨q0,q4⟩ := range_b h ox
    have ax : 0 ≤ loss A o x := sub_nonneg.mpr (hm x)
    unfold cost fee
    interval_cases b A o x <;> simp [hk] at bound <;> linarith
  have s := sum_le_sum (s:=redNeighbors A o) (fun i hi => p i hi)
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_redNeighbors h,hk] at s
  have f := budget h (Or.inr hk)
  rw [hk] at f; norm_num at f
  have cap : (∑ i ∈ redNeighbors A o, b A o i) ≤ 6 := by omega
  have u (x : V) (hx : x ∈ redNeighbors A o) : 4 ≤ 4*b A o x + side A o x := by
    have ox := mem_redNeighbors.mp hx
    by_cases zx : b A o x = 0
    · have step (y : V) (hy : y ∈ redCommon A o x) : 1 ≤ b A o y := by
        obtain ⟨oy,xy⟩ := mem_redCommon.mp hy
        have t := tree h (show 18 ≤ deg A o by omega) ox oy (.inl hk.ge) xy (cl _ ox) (cl _ oy)
        have a := disj_side h cl ox oy xy
        omega
      have m := sum_le_sum (s:=redCommon A o x) fun y hy => step y hy
      rw [sum_const,nsmul_eq_mul,card_redCommon h] at m
      have qx : common A o x = 4 := by unfold b at zx; omega
      unfold side; linarith
    · have p0 : 0 ≤ side A o x := sum_nonneg fun i hi => (range_b h (mem_redCommon.mp hi).1).1
      have z := (range_b h ox).1; omega
  have m := sum_le_sum (s:=redNeighbors A o) (fun i hi => u i hi)
  rw [sum_const,nsmul_eq_mul,card_redNeighbors h,hk,sum_add_distrib,← mul_sum] at m
  linarith only [cap,m,side_sum h o]

end

end LeapsInBounds.Proofs.BookRamsey518
