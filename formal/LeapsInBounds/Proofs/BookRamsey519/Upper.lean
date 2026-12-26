module

public import LeapsInBounds.Proofs.BookRamsey519.Tree

@[expose] public section

/-!
# An upper bound of 48 for the five-page and nineteen-page books
-/

namespace LeapsInBounds.Proofs.BookRamsey519

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 48
variable {A : V → V → ℤ}


open LeapsInBounds.Proofs.BookRamsey520 (k4_sum)
variable (h : Avoiding 4 18 A)
include h

theorem piece {o x : V} (hk : deg A o = 19) (hm : ∀ v, deg A v ≤ 19)
    (hC : Center A o x) {y : V} (hy : y ∈ redCommon A o x) :
    42 ≤ cost A o y + ∑ z ∈ redCommon A o y, cost A o z := by
  obtain ⟨ox,dx,cx,qx,qne⟩ := hC
  obtain ⟨oy,xy⟩ := mem_redCommon.mp hy
  have qy := qne y hy
  have py := prices h hm oy
  by_cases cy : clearAt A o y
  · have t := tree h hk ox oy xy cx cy
    rw [sum_congr (s₁:=redCommon A o x) rfl (fun z hz => qne z hz),
      sum_const,nsmul_eq_mul,card_redCommon h,qx] at t
    have m := sum_le_sum (s:=redCommon A o y) fun i hi =>
      (prices h hm (mem_redCommon.mp hi).1).2.2
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_redCommon h,qy] at m
    linarith only [m,t,py.1]
  · unfold clearAt at cy
    push Not at cy
    obtain ⟨z,hz,w,hw,b⟩ := cy
    obtain ⟨oz,yz⟩ := mem_redCommon.mp hz
    obtain ⟨ow,yw⟩ := mem_redCommon.mp hw
    have zw : A z w = 1 := (h.binary z w).resolve_left b
    have total := k4_sum h oy oz ow yz yw zw
    rw [hk] at total; norm_num at total
    have enough : 8 ≤ loss A y + loss A z + loss A w := by unfold loss; linarith
    have pos (i : V) (hi : i ∈ redCommon A o y) :=
      (prices h hm (mem_redCommon.mp hi).1).1
    have s : cost A o z + cost A o w ≤ ∑ i ∈ redCommon A o y, cost A o i := by
      have u : ({z,w} : Finset V) ⊆ redCommon A o y := by
        intro j hj
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with rfl|rfl <;> assumption
      simpa [red_ne h zw] using sum_le_sum_of_subset_of_nonneg u
        (f:=cost A o) (fun i hi _ => pos i hi)
    linarith only [s,enough,py.2.1,(prices h hm oz).2.1,(prices h hm ow).2.1]

theorem local_sum (o y : V) (f : V → ℤ) :
    (∑ z ∈ redCommon A o y, f z) = ∑ z ∈ redNeighbors A o, A y z * f z := by
  have e : redCommon A o y = (redNeighbors A o).filter (fun z => A y z = 1) := by
    ext z; simp
  rw [e,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  rcases h.binary y z with e|e <;> simp [e]

theorem contradiction_at {o x : V} (hk : deg A o = 19) (hm : ∀ v, deg A v ≤ 19)
    (hC : Center A o x) : False := by
  have s := sum_le_sum (s:=redCommon A o x) fun _ hy => piece h hk hm hC hy
  obtain ⟨ox,dx,cx,qx,_⟩ := hC
  have free : cost A o x = 0 := by norm_num [cost,fee,loss,dx,qx]
  have id : (∑ y ∈ redCommon A o x, ∑ z ∈ redCommon A o y, cost A o z) =
      ∑ z ∈ redNeighbors A o, ways A o x z * cost A o z := by
    simp_rw [local_sum h o _ (cost A o)]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by rw [← sum_mul]; rfl
  rw [sum_const,nsmul_eq_mul,card_redCommon h,qx,sum_add_distrib,id,local_sum h,
    ← sum_add_distrib] at s
  have t : (∑ z ∈ redNeighbors A o, (A x z * cost A o z + ways A o x z * cost A o z))
      ≤ ∑ z ∈ redNeighbors A o, cost A o z := by
    apply sum_le_sum; intro z hz
    by_cases ne : x=z
    · subst z; simp [free]
    have oz := mem_redNeighbors.mp hz
    rw [← add_mul]
    exact mul_le_of_le_one_left (prices h hm oz).1 (ways_limit h hk ox cx oz ne)
  linarith only [budget h hk,s,t]

theorem no_avoiding : False := by
  obtain ⟨o,_,m⟩ := exists_max_image univ (deg A) univ_nonempty
  have mp (i : V) := m i (mem_univ i)
  have hk := max_exact h o mp
  have hm (i : V) : deg A i ≤ 19 := by rw [← hk]; exact mp i
  obtain ⟨x,hx⟩ := center_exists h hk hm
  exact contradiction_at h hk hm hx

omit h in
theorem book_ramsey_5_19_upper : LeapsInBounds.BookRamsey.UpperBound 5 19 48 :=
  upperBound_of_no_avoiding (r:=4) (b:=18) (by decide) (by decide) (fun _ => no_avoiding)

end LeapsInBounds.Proofs.BookRamsey519
