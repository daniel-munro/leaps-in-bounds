import LeapsInBounds.Proofs.Rim.Profiles

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


def tax (M : Grid) (i : Ix) := penalty M i - 2*heavy M i

variable {M : Grid} {i j t : Ix}
structure CaseA (M : Grid) : Prop where
  valid : Candidate M
  left : AType M
  right : AType (flipBoard M)

namespace CaseA
variable (A : CaseA M)

include A in
theorem good : Good M := ⟨A.valid,A.right.top,fullA A.valid A.left A.right,
    fullA (reverse A.valid) A.right A.left⟩

include A in
theorem six (w : wt M i = 6) (e : j ∈ near M i) : wt M j = 6 := by
  have h := near_small A.good.full (by omega) e
  have l := A.left.rows j
  omega

include A in
theorem size (w : wt M i = 6) : ((near M i).card : ℤ) + hit M i = 7 := by
  have n := meetsA A.valid A.right i
  rw [near_size]
  omega

include A in
theorem amount (w : wt M i = 6) : ∑ j ∈ near M i, hit M j = 11 :=
  (near_load A.good w).trans A.right.count


include A

theorem tax_sum : ∑ i, tax M i ≤ 2 := by
  have b := penalty_bound A.valid A.right.top
  rw [A.right.count] at b
  unfold tax
  rw [sum_sub_distrib,← mul_sum,← pop,A.left.count]
  omega

theorem tax_nn (i : Ix) : 0 ≤ tax M i := by
  have v := A.left.range i
  simp only [eleven,List.mem_cons,List.not_mem_nil,typ,Prod.mk.injEq] at v
  unfold tax penalty heavy hi
  rcases v with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|q <;>
    first | contradiction | (rw [a,b]; decide)

omit A in
theorem tax4 (u : wt M i = 6) (x : hit M i = 4) : tax M i = 2 := by
  unfold tax penalty heavy hi
  rw [u,x];decide

theorem no4 (i : Ix) : hit M i ≤ 3 := by
  by_contra! l
  have v := A.left.rows i
  have x : hit M i = 4 := by omega
  have u : wt M i = 6 := by omega
  have e := A.size u
  have n : (misses M i).card = 2 := by rw [near_size] at e;omega
  have low (j) (m : j ∈ misses M i) : hit M j ≤ 3 := by
    have d := (miss_iff.mp m).1
    have y := A.left.rows j
    by_contra! p
    have f := (price_pair _ A.tax_nn d).trans A.tax_sum
    rw [tax4 u x,tax4 (by omega : wt M j = 6) (by omega)] at f
    omega
  have g := sum_le_card_nsmul (misses M i) (hit M) 3 low
  rw [missing_load A.good,A.right.count,u,x,n,nsmul_eq_mul] at g
  omega

theorem some3 : ∃ i, wt M i = 6 ∧ hit M i = 3 := by
  by_contra! no
  have l (i) (_ : i ∈ (univ : IdxSet)) : hit M i ≤ 2 := by
    have v := A.left.rows i
    have t := no i
    have b := A.no4 i
    omega
  have a := sum_le_sum l
  rw [total_load A.right.top,A.right.count,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at a
  omega

theorem near_three (u : wt M i = 6) (x : hit M i = 3) :
    (near M i).card = 4 := by have := A.size u;omega

theorem one_two (u : wt M i = 6) (x : hit M i = 3) :
    ∃ t ∈ near M i, hit M t = 2 ∧ ∀ j ∈ near M i, j ≠ t → hit M j = 3 := by
  have v := A.amount u
  have b := A.near_three u x
  exact almost 3 (f := hit M) (fun z _ => A.no4 z) (by omega)

theorem lo (u : wt M i = 6) (x : hit M i = 3) (j : Ix) (h : j ∈ near M i) : 2 ≤ hit M j := by
  obtain ⟨t,_,et,p⟩ := A.one_two u x
  by_cases ne : j = t
  · rw [ne,et]
  · rw [p j h ne]; decide

theorem match_three (u : wt M i = 6) (x : hit M i = 3)
    (e : j ∈ misses M i) (y : hit M j = 3) : near M i = near M j := by
  have v := A.six u (near_of_miss e)
  have a := A.near_three u x
  have b := A.near_three v y
  have h := meet_two e
  have k := card_sdiff_add_card_inter (near M i) (near M j)
  obtain ⟨z,hz,tz,q⟩ := A.one_two v y
  have sub : (near M j).erase z ⊆ near M i ∩ near M j := by
    intro t ht
    obtain ⟨ne,p⟩ := mem_erase.mp ht
    exact mem_inter.mpr ⟨force_three A.good u v (by omega) p (le_of_eq (q t p ne).symm),p⟩
  have r := card_le_card sub
  rw [card_erase_of_mem hz,b] at r
  exact equal_parts A.good u v (A.lo v y) (by omega) (a.trans b.symm)

theorem impossible : False := by
  obtain ⟨i,u,x⟩ := A.some3
  obtain ⟨t,ht,xt,p⟩ := A.one_two u x
  have v := A.six u ht
  have su : near M i ⊆ near M t := by
    intro j hj
    by_cases a : j = t
    · rw [a]; exact self_near _ _
    by_cases b : j = i
    · rw [b]; exact near_comm.mp ht
    have e := A.match_three u x ((near_iff.mp hj).resolve_left b) (p j hj a)
    exact near_comm.mp (e ▸ ht)
  have n := near_minimum A.good u v (fun j _ => by have := A.left.rows j;omega) su
  have c := A.size u
  have d := A.size v
  rw [n] at c
  omega
