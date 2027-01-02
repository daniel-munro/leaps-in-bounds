import LeapsInBounds.Proofs.Fringe.Intersection
import LeapsInBounds.Proofs.Fringe.Cliques

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


open LeapsInBounds.Zarankiewicz

variable {M : Grid} {i j t : Ix}

theorem all_equal {s : IdxSet} {f : Ix → ℤ} (c : ℤ)
    (lo : ∀ i ∈ s, c ≤ f i)
    (n : ∑ i ∈ s, f i = (s.card : ℤ)*c) (x : Ix) (hx : x ∈ s) : f x = c := by
  by_contra ne
  have a : ∑ _i ∈ s, c < ∑ i ∈ s, f i :=
    sum_lt_sum lo ⟨x,hx,lt_of_le_of_ne (lo _ hx) (Ne.symm ne)⟩
  rw [sum_const,nsmul_eq_mul,n] at a
  exact lt_irrefl _ a

theorem all_below {s : IdxSet} {f : Ix → ℤ} (c : ℤ)
    (up : ∀ i ∈ s, f i ≤ c)
    (n : ∑ i ∈ s, f i = (s.card : ℤ)*c) (x : Ix) (hx : x ∈ s) : f x = c := by
  by_contra ne
  have a : ∑ i ∈ s, f i < ∑ _i ∈ s, c :=
    sum_lt_sum up ⟨x,hx,lt_of_le_of_ne (up _ hx) ne⟩
  rw [sum_const,nsmul_eq_mul,n] at a
  exact lt_irrefl _ a

theorem almost {s : IdxSet} {f : Ix → ℤ} (c : ℤ)
    (up : ∀ i ∈ s, f i ≤ c)
    (n : ∑ i ∈ s, f i = (s.card : ℤ)*c-1) :
    ∃ t ∈ s, f t = c-1 ∧ ∀ j ∈ s, j ≠ t → f j = c := by
  have p : ∃ t ∈ s, f t ≠ c := by
    by_contra! no
    rw [sum_congr rfl no,sum_const,nsmul_eq_mul] at n
    omega
  obtain ⟨t,ht,ne⟩ := p
  have h := sum_le_sum (s := s.erase t) (f := f) (g := fun _ => c)
    (fun i hi => up _ (mem_erase.mp hi).2)
  have e := add_sum_erase s f ht
  have siz : ((s.erase t).card : ℤ) = s.card-1 := by
    rw [card_erase_of_mem ht,Nat.cast_sub (card_pos.mpr ⟨_,ht⟩ : 1 ≤ s.card),Nat.cast_one]
  rw [sum_const,nsmul_eq_mul] at h
  have lt := lt_of_le_of_ne (up _ ht) ne
  have k : ((s.erase t).card : ℤ)*c = (s.card : ℤ)*c-c := by rw [siz];ring
  have low : f t = c-1 := by omega
  refine ⟨t,ht,low,fun j hj d =>
    all_below (s := s.erase t) (f := f) c (fun i hi => up _ (mem_erase.mp hi).2)
      (by omega) j (mem_erase.mpr ⟨d,hj⟩)⟩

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
theorem size (w : wt M i = 6) : ((near M i).card : ℤ) + hit M i = 8 := by
  have n := meetsA A.valid A.right i
  rw [near_size]
  omega

include A in
theorem amount (w : wt M i = 6) : ∑ j ∈ near M i, hit M j = 15 :=
  (near_load A.good w).trans A.right.count

include A in
theorem top5 (w : wt M i = 6) (x : hit M i = 5) (e : j ∈ near M i) : hit M j = 5 := by
  have n := A.size w
  have a := A.amount w
  exact all_below (f := hit M) 5 (fun k _ => by have := A.left.rows k; omega) (by omega) _ e

include A in
theorem four (w : wt M i = 6) (x : hit M i = 4) :
    ∃ t ∈ near M i, hit M t = 3 ∧ ∀ j ∈ near M i, j ≠ t → hit M j = 4 := by
  have up (j) (e : j ∈ near M i) : hit M j ≤ 4 := by
    have := A.left.rows j
    by_contra! r
    have v := A.top5 (A.six w e) (by omega) (near_comm.mp e)
    omega
  have n := A.size w
  have a := A.amount w
  exact almost 4 up (by omega)

include A in
theorem least (w : wt M i = 6) (x : hit M i = 4) (k : Ix) (e : k ∈ near M i) :
    3 ≤ hit M k := by
  obtain ⟨t,_,et,p⟩ := A.four w x
  by_cases d : k = t
  · rw [d,et]
  · exact (p k e d).symm ▸ (by decide : (3:ℤ) ≤ 4)

include A in
theorem no_four (w : wt M i = 6) : hit M i ≠ 4 := by
  intro x
  obtain ⟨t,ht,et,p⟩ := A.four w x
  have u := A.six w ht
  have n := A.size w
  have z := A.size u
  have h : near M i ⊆ near M t := by
    intro j hj
    by_cases d : j = t
    · rw [d]; exact self_near _ _
    by_cases f : j = i
    · rw [f]; exact near_comm.mp ht
    have a := p j hj d
    have b := A.six w hj
    have c := A.size b
    have same := small_same A.good w b ((near_iff.mp hj).resolve_left f)
      (A.least b a) (by omega) (by omega)
    exact near_comm.mp (same ▸ ht)
  have eq := near_minimum A.good w u (fun z _ => by have := A.left.rows z; omega) h
  rw [eq] at n
  omega

include A in
theorem some_five : ∃ i, wt M i = 6 ∧ hit M i = 5 := by
  by_contra! no
  have l (i) (_ : i ∈ (univ : IdxSet)) : hit M i + heavy M i ≤ 3 := by
    have := A.left.rows i
    have x := no i
    have z := A.no_four (i := i)
    unfold heavy hi
    split <;> omega
  have a := sum_le_sum l
  rw [sum_add_distrib,total_load A.right.top,A.right.count,← pop,A.left.count,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at a
  exact (by decide : ¬((7:ℤ)*15+15 ≤ ((38:ℕ) : ℤ)*3)) a

include A in
theorem five_same (w : wt M i = 6) (x : hit M i = 5) (e : j ∈ near M i) :
    near M i = near M j := by
  by_cases k : j = i
  · rw [k]
  have y := A.top5 w x e
  have z := A.six w e
  have h := meet_two ((near_iff.mp e).resolve_left k)
  have l := card_sdiff_add_card_inter (near M i) (near M j)
  have u := A.size w
  have v := A.size z
  apply same_parts A.good w z _ (by omega) (by omega)
  intro t ht
  rw [A.top5 z y ht]; decide

include A in
theorem rest (w : wt M i = 6) (x : hit M i = 5) (u : wt M j = 6)
    (nj : j ∉ near M i) : hit M j = 3 := by
  have v := A.size w
  have e : ∑ t ∈ near M i, fee M t = 6 := by
    have p (t) (ht : t ∈ near M i) : fee M t = 2 := by
      unfold fee penalty heavy hi
      rw [A.top5 w x ht,A.six w ht]
      decide
    rw [sum_congr rfl p,sum_const,nsmul_eq_mul]; omega
  have m := sum_le_sum_of_subset_of_nonneg (f := fee M)
    (subset_univ (insert j (near M i))) (fun t _ _ => fee_ok A.left t)
  rw [sum_insert nj,e] at m
  have b := fee_bound A.valid A.left A.right
  have f : fee M j ≤ 0 := by omega
  unfold fee penalty heavy hi at f
  rw [u,ite_eq_right (by decide : ¬ (7:ℤ) ≤ 6)] at f
  have y := A.no_four u
  by_contra bad
  have h : 0 < (hit M j-3)*(hit M j-4) := by
    rcases lt_or_gt_of_ne bad with l|l
    · exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · exact mul_pos (by omega) (by omega)
  omega

include A in
theorem choice (w : wt M i = 6) : hit M i = 3 ∨ hit M i = 5 := by
  obtain ⟨k,u,v⟩ := A.some_five
  by_cases p : i ∈ near M k
  · exact .inr (A.top5 u v p)
  · exact .inl (A.rest u v w p)

include A in
theorem top3 (w : wt M i = 6) (x : hit M i = 3) (e : j ∈ near M i) : hit M j = 3 := by
  have u := A.six w e
  apply (A.choice u).resolve_right
  intro l
  have := A.top5 u l (near_comm.mp e)
  omega

include A in
theorem pos (w : wt M i = 6) (j : Ix) (e : j ∈ near M i) : 3 ≤ hit M j := by
  have := A.choice (A.six w e)
  omega

include A in
theorem big (w : wt M i = 6) (x : hit M i = 3) : (near M i).card = 5 := by
  have := A.size w
  omega

include A in
theorem small (w : wt M i = 6) (x : hit M i = 5) : (near M i).card = 3 := by
  have := A.size w
  omega

include A in
theorem tall_two (h : i ∈ tall M) : hit M i = 2 := by
  have e := meetsA A.valid A.right i
  rw [A.good.full i h,card_empty,A.left.top _ h] at e
  omega

include A in
theorem flip : CaseA (flipBoard M) := ⟨reverse A.valid,A.right,A.left⟩
