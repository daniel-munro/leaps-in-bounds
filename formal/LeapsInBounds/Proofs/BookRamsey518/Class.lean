module

public import LeapsInBounds.Proofs.BookRamsey518.Rare

@[expose] public section

/-!
# Counting exceptions to local degree four
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


variable (h : Avoiding 4 17 A) {o : V} (hk : deg A o = 18)
    (hm : ∀ i, deg A i ≤ deg A o) (cl : clear A o)
include h hk hm cl

omit hm cl in
theorem rare_even : Even (∑ x ∈ Rare A o, b A o x) := by
  let f := fun x y => A o x * (A o y * A y x)
  have fs : ∀ x y, f x y = f y x := by
    intro x y
    unfold f
    rw [h.symm x y]
    ring
  have f0 : ∀ x, f x x = 0 := by intro x; simp [f,h.loopless]
  obtain ⟨k,e⟩ := BookRamsey520.even_sym_sum f fs f0
  have eq : (∑ x ∈ redNeighbors A o, common A o x) = k + k := by
    rw [← e,redNeighbors,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold common f
    rw [← mul_sum]
    rcases h.binary o x with ex|ex <;> simp [ex]
  have rem : (∑ x ∈ Rare A o, b A o x) = ∑ x ∈ redNeighbors A o, b A o x := by
    rw [Rare,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases ex : b A o x = 0 <;> simp [ex]
  rw [rem]
  unfold b
  rw [sum_sub_distrib,eq,sum_const,nsmul_eq_mul,card_redNeighbors h,hk]
  exact ⟨36-k, by ring⟩

theorem pay_budget : (∑ x ∈ Rare A o, pay A o x) ≤ 72 := by
  have dis : (↑(Rare A o) : Set V).PairwiseDisjoint (bundle A o) := by
    intro x hx y hy ne
    exact bundle_disj h hk hm cl hx hy ne
  have sub : (Rare A o).biUnion (bundle A o) ⊆ redNeighbors A o := by
    intro i hi
    obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
    exact bundle_sub (rare_iff.mp hx).1 hi
  unfold pay
  rw [← sum_biUnion dis]
  exact le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ hi _ =>
    (prices h hm (mem_redNeighbors.mp hi)).1)) (budget72 h hk)

theorem price_two {x : V} (hx : x ∈ Rare A o) (bx : b A o x = 2) :
    41 ≤ pay A o x := by
  have ox := (rare_iff.mp hx).1
  apply pay_full h hk hm cl hx (by omega)
  intro y hy
  obtain ⟨oy,xy⟩ := mem_redCommon.mp hy
  by_contra by'
  have yr := rare_iff.mpr ⟨oy,by'⟩
  have ny := (rare_range h hk hm cl yr).1
  have cy := (rare_cost h hk hm cl yr).1
  have total := cost_pair h hk hm ox oy (red_ne h xy)
  have lo := nb_one h ox (cl _ ox) (by omega) hy
  have ex : cost A o x = 12 + 14 * loss A o x := by unfold cost fee; rw [bx]; ring
  omega

theorem pay_bounds {x : V} (hx : x ∈ Rare A o) :
    21 ≤ pay A o x ∧ (b A o x ≠ 3 → 32 ≤ pay A o x) ∧
    (b A o x = 2 → 41 ≤ pay A o x) := by
  have ox := (rare_iff.mp hx).1
  have ge : cost A o x ≤ pay A o x :=
    single_le_sum (f:=cost A o) (s:=bundle A o x)
      (fun _ hi => (prices h hm (mem_redNeighbors.mp (bundle_sub ox hi))).1)
      (show x ∈ bundle A o x by simp)
  obtain ⟨lo,hi⟩ := rare_range h hk hm cl hx
  have c := rare_cost h hk hm cl hx
  refine ⟨c.1.trans ge,?_,price_two h hk hm cl hx⟩
  intro d
  rcases (show b A o x = 2 ∨ b A o x = 4 by omega) with e|e
  · have := price_two h hk hm cl hx e; omega
  · exact (c.2.2 e).trans ge

theorem rare_card : (Rare A o).card ≤ 2 := by
  have sum := pay_budget h hk hm cl
  have est := sum_le_sum (s:=Rare A o) fun _ hi => (pay_bounds h hk hm cl hi).1
  rw [sum_const,nsmul_eq_mul] at est
  by_contra fail
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp (show (Rare A o).card = 3 by omega)
  have all3 (i : V) (hi : i ∈ Rare A o) := pay_bounds h hk hm cl hi
  have px := all3 x (by simp [eq])
  have py := all3 y (by simp [eq])
  have pz := all3 z (by simp [eq])
  obtain ⟨n,par⟩ := rare_even h hk
  simp [eq, xy, xz, yz] at sum par
  have bx : b A o x = 3 := by by_contra ne; have := px.2.1 ne; omega
  have by' : b A o y = 3 := by by_contra ne; have := py.2.1 ne; omega
  have bz : b A o z = 3 := by by_contra ne; have := pz.2.1 ne; omega
  omega


theorem exceptions {x y : V} (hx : x ∈ Rare A o) (hy : y ∈ redCommon A o x)
    (fy : b A o y = 0) : Rare A o = {x} ∧ b A o x = 2 := by
  have ox := (rare_iff.mp hx).1
  obtain ⟨lo,hi⟩ := rare_range h hk hm cl hx
  have cy := card_pos.mpr (show (redCommon A o x).Nonempty from ⟨y,hy⟩)
  have eq := b_card h ox
  have sole (bx : b A o x = 3) : ∀ i ∈ redCommon A o x, b A o i = 0 := by
    obtain ⟨z,hz⟩ := card_eq_one.mp (show (redCommon A o x).card = 1 by omega)
    intro i hi
    have iy : i = y := by rw [hz,mem_singleton] at hi hy; exact hi.trans hy.symm
    rwa [iy]
  have px : 41 ≤ pay A o x := by
    rcases (show b A o x = 2 ∨ b A o x = 3 by omega) with bx|bx
    · exact price_two h hk hm cl hx bx
    · exact pay_full h hk hm cl hx (by omega) (sole bx)
  obtain ⟨n,par⟩ := rare_even h hk
  have card := rare_card h hk hm cl
  have pos := card_pos.mpr (show (Rare A o).Nonempty from ⟨x,hx⟩)
  rcases (show (Rare A o).card = 1 ∨ (Rare A o).card = 2 by omega) with cs|cs
  · obtain ⟨z,hz⟩ := card_eq_one.mp cs
    rw [hz,mem_singleton] at hx
    rw [hz, sum_singleton, ← hx] at par
    exact ⟨by rwa [hx],by omega⟩
  · let D := (Rare A o).erase x
    have kd : D.card = 1 := by unfold D; rw [card_erase_of_mem hx,cs]
    obtain ⟨z,hz⟩ := card_eq_one.mp kd
    have zm : z ∈ (Rare A o).erase x := show z ∈ D by simp [hz]
    obtain ⟨zx,zr⟩ := mem_erase.mp zm
    have sep : Rare A o = {x,z} := by
      calc
        Rare A o = insert x D := (insert_erase hx).symm
        _ = _ := by rw [hz]
    rw [sep,sum_insert (by simp [zx.symm]),sum_singleton] at par
    have total := pair_pay h hk hm cl zr hx zx
    have bz : b A o z = 3 := by
      by_contra nz
      have := (pay_bounds h hk hm cl zr).2.1 nz
      omega
    have bx : b A o x = 3 := by omega
    have full : ∀ j ∈ redCommon A o z, b A o j = 0 := by
      intro j hj
      obtain ⟨oj,zj⟩ := mem_redCommon.mp hj
      by_contra nj
      have jr := rare_iff.mpr ⟨oj,nj⟩
      simp only [sep,mem_insert,mem_singleton] at jr
      rcases jr with e|e
      · subst j
        exact (rare_iff.mp zr).2 (sole bx z (mem_redCommon.mpr ⟨(rare_iff.mp zr).1,rev h zj⟩))
      · exact (red_ne h zj) e.symm
    have pz := pay_full h hk hm cl zr (by omega) full
    omega

end LeapsInBounds.Proofs.BookRamsey518
