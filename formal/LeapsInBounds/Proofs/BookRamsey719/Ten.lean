module

public import LeapsInBounds.Proofs.BookRamsey719.Packing

@[expose] public section

/-!
# At order ten there is a four-cycle with exactly one vertex of degree 22
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o i j : V}

/-- Four neighbours of the root, with internal minimum degree two and total loss one. -/
structure Four (A : Graph) (o : V) (s : Finset V) : Prop where
  sub : s ⊆ redNeighbors A o
  size : (s.card:ℤ) = 4
  degrees : ∑ i ∈ s, deg A i = 91
  two : ∀ i ∈ s, 2 ≤ contacts A s i

variable (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (ho : deg A o = 23)
    (ten : (good A o).card = 10)
include h mx ho ten

theorem ten_tight :
    unused A (redNeighbors A o) ≤ 4 ∧ ∀ x ∈ redNeighbors A o, common A o x = 6 := by
  have a := local_bound h mx ho
  have q := unused_nn h (redNeighbors A o)
  have n := sn h o
  refine ⟨by omega, fun x hx => ?_⟩
  have e := mem_redNeighbors.mp hx
  have := ds h e
  have := dn h o x
  rw [red h e]
  omega

theorem ten_low (hi : i ∈ fringe A o) : deg A i = 22 := by
  have q := (ten_tight h mx ho ten).2
  have s (j) (hj : j ∈ fringe A o) : 1 ≤ loss A 23 j := by
    obtain ⟨oj,nj⟩ := mem_sdiff.mp hj
    have a : deg A j ≠ 23 := fun t => nj (mem_good.mpr ⟨mem_redNeighbors.mp oj,t,q j oj⟩)
    have := mx j
    unfold loss
    omega
  have z := single_le_sum (s:=fringe A o) (f:=fun j => loss A 23 j - 1)
    (fun j hj => sub_nonneg.mpr (s j hj)) hi
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,fringe_card h ho] at z
  have t : ∑ j ∈ fringe A o, loss A 23 j ≤ near A 23 o := by
    rw [← near_nei h]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun x _ _ => sub_nonneg.mpr (mx x)
  have b := (price23 h mx ho).2.1
  have l := s i hi
  change 1 ≤ 23-deg A i at l
  change 23-deg A i-1 ≤ _ at z
  linarith! only [z,t,b,l,show ((good A o).card:ℤ) = 10 by omega]

theorem ten_deg (hi : i ∈ good A o) : count A o i = 3 := by
  have := weak_degree h mx ho hi
  have := (count_range h mx ho hi).1
  omega

theorem ten_fringe : ∃ y ∈ fringe A o, 1 < (nb A (good A o) y).card := by
  let s := good A o
  let t := fringe A o
  have l (i) (hi : i ∈ s) : contacts A t i = 3 := by
    rw [← nb_card h, fringe_degree h hi, ten_deg h mx ho ten hi]; rfl
  by_contra! n
  have p (y) (hy : y ∈ t) : contacts A s y ≤ 1 := by
    rw [← nb_card h]
    exact_mod_cast n y hy
  have r := sum_le_sum p
  rw [exchange h,sum_congr rfl l,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at r
  unfold s t at r
  rw [fringe_card h ho,ten] at r
  norm_num at r

theorem ten_meet (hi : i ∈ good A o) (hj : j ∈ good A o) (ne : i ≠ j) (ij : A i j = 0) :
    ∃ x ∈ good A o, A i x = 1 ∧ A j x = 1 := by
  let s := good A o
  let t := nb A s i
  have d : (t.card:ℤ) = 3 := (nb_card h s i).trans (ten_deg h mx ho ten hi)
  have r : (∑ x ∈ s, contacts A t x) = 9 := by
    rw [exchange h, sum_congr rfl (show ∀ y ∈ t, contacts A s y = 3 from fun y hy =>
      ten_deg h mx ho ten (nb_sub _ _ _ hy)),sum_const,nsmul_eq_mul,d]; rfl
  by_contra! n
  have z : contacts A t j = 0 := by
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨gx,ix⟩ := mem_nb.mp hx
    exact (h.binary j x).resolve_right (n x gx ix)
  have bound (x : V) (hx : x ∈ s) :
      A i x + contacts A t x + (if j = x then 1 else 0) ≤ 1 + (if i = x then 2 else 0) := by
    by_cases a : i = x
    · subst x
      have w : contacts A t i = 3 := (contact_one h i s).trans (ten_deg h mx ho ten hi)
      simp [w,h.loopless,ne.symm]
    by_cases b : j = x
    · subst x; simp [ij,z,ne]
    rw [ite_eq_right a,ite_eq_right b,add_zero,add_zero]
    exact dist_two h mx ho hi hx a
  have p := sum_le_sum bound
  have sc : s.card = 10 := ten
  have u : (∑ x ∈ s, A i x) = 3 := ten_deg h mx ho ten hi
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,r,u,sum_const,nsmul_eq_mul,
    sum_ite_eq,sum_ite_eq,ite_eq_left hi,ite_eq_left hj,sc] at p
  norm_num at p

theorem ten_four : ∃ s, Four A o s := by
  obtain ⟨y,hy,cy⟩ := ten_fringe h mx ho ten
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp cy
  obtain ⟨ga,ya⟩ := mem_nb.mp ha
  obtain ⟨gb,yb⟩ := mem_nb.mp hb
  obtain ⟨oy,ny⟩ := mem_sdiff.mp hy
  have ne : A a b = 0 := by
    obtain ⟨oa,da,qa⟩ := mem_good.mp ga
    rcases h.binary a b with e|e
    · exact e
    have u := independent h mx oa ho da qa (mem_redCommon.mpr ⟨(mem_good.mp gb).1,e⟩)
      (mem_redCommon.mpr ⟨mem_redNeighbors.mp oy,flip h ya⟩)
    have := flip h yb
    omega
  obtain ⟨x,gx,ax,bx⟩ := ten_meet h mx ho ten ga gb ab ne
  have ay := (red_ne h ya).symm
  have by' := (red_ne h yb).symm
  have an := red_ne h ax
  have bn := red_ne h bx
  have xy : x ≠ y := fun e => ny (e ▸ gx)
  let s : Finset V := {a,b,x,y}
  refine ⟨s,?_,?_,?_,?_⟩
  · intro z hz
    have u := good_sub A o ga
    have v := good_sub A o gb
    have w := good_sub A o gx
    simp only [s,mem_insert,mem_singleton] at hz
    rcases hz with rfl'|rfl'|rfl'|rfl' <;> subst z <;> assumption
  · simp [s,ab,an,bn,ay,by',xy]
  · simp [s,ab,an,bn,ay,by',xy,(mem_good.mp ga).2.1,(mem_good.mp gb).2.1,
      (mem_good.mp gx).2.1,ten_low h mx ho ten hy]
  · intro z hz
    have nn := nonneg h x y
    have mm := nonneg h y x
    simp only [s,mem_insert,mem_singleton] at hz
    rcases hz with rfl'|rfl'|rfl'|rfl' <;> subst z <;>
      simp [s,contacts,ab,an,bn,ay,by',xy,ax,bx,ya,yb,flip h ax,flip h bx,flip h ya,flip h yb,
        ne,flip h ne,h.loopless] <;> omega
end LeapsInBounds.Proofs.BookRamsey719
