import LeapsInBounds.Proofs.Rim.Intersection
import LeapsInBounds.Proofs.Rim.Cliques
import LeapsInBounds.Proofs.Rim.Local

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


open LeapsInBounds.Zarankiewicz
variable {M : Grid} {i j : Ix}

structure AType (M : Grid) : Prop where
  count : pop M = 11
  range : Within M eleven

structure BType (M : Grid) : Prop where
  count : pop M = 12
  range : Within M twelve

theorem AType.rows (a : AType M) (i : Ix) :
    (wt M i = 6 ∧ 1 ≤ hit M i ∧ hit M i ≤ 4) ∨
    (wt M i = 7 ∧ hit M i = 1) := by
  have v := a.range i
  simp only [eleven,List.mem_cons,List.not_mem_nil,typ,Prod.mk.injEq] at v
  rcases v with p|p|p|p|p|p <;> first | contradiction | omega

theorem BType.rows (a : BType M) (i : Ix) :
    (wt M i = 5 ∧ 3 ≤ hit M i ∧ hit M i ≤ 4) ∨
    (wt M i = 6 ∧ 2 ≤ hit M i ∧ hit M i ≤ 3) ∨
    (wt M i = 7 ∧ 1 ≤ hit M i ∧ hit M i ≤ 2) := by
  have v := a.range i
  simp only [twelve,List.mem_cons,List.not_mem_nil,typ,Prod.mk.injEq] at v
  rcases v with p|p|p|p|p|p|p <;> first | contradiction | omega

theorem AType.top (a : AType M) : regularTop M := by
  intro i h
  rw [tall_iff] at h
  have := a.rows i
  omega

theorem BType.top (a : BType M) : regularTop M := by
  intro i h
  rw [tall_iff] at h
  have := a.rows i
  omega

theorem total_load (r : regularTop (flipBoard M)) : ∑ i, hit M i = 7 * pop (flipBoard M) := by
  rw [hit_sum,pop,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ tall (flipBoard M)
  · rw [r i h]
  rw [tall_iff] at h
  simp [heavy,hi,h]

def penalty (M : Grid) (i : Ix) := (hit M i-2)*(hit M i-3)

theorem penalty_bound (H : Candidate M) (r : regularTop (flipBoard M)) :
    ∑ i, penalty M i ≤ pop (flipBoard M) * (pop (flipBoard M) - 1) -
      28 * pop (flipBoard M) + 222 := by
  have e (i : Ix) : penalty M i =
      hit M i*(hit M i-1) - 4*hit M i + 6 := by unfold penalty; ring
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,total_load r,sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin]
  push_cast
  linarith only [hit_pairs H]

theorem price_pair (f : Ix → ℤ) (n : ∀ i, 0 ≤ f i)
    (a : i ≠ j) : f i + f j ≤ ∑ k, f k := by
  calc
    _ = ∑ k ∈ ({i,j} : IdxSet), f k := by simp [a]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => n k)

theorem sum_meet_formula (H : Candidate M)
    (q : ∀ j, wt (flipBoard M) j - 1 =
      5 + heavy (flipBoard M) j - light (flipBoard M) j) (i : Ix) :
    ((misses M i).card : ℤ) + 5*wt M i + hit M i -
        load M (light (flipBoard M)) i = 36 := by
  have a := all_meet H i
  simp_rw [q] at a
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,adj_wt] at a
  unfold hit load
  linarith only [a]

theorem meetsA (H : Candidate M) (b : AType (flipBoard M)) (i : Ix) :
    ((misses M i).card : ℤ) + 5*wt M i + hit M i = 36 := by
  have e (j) : wt (flipBoard M) j - 1 = 5 + heavy (flipBoard M) j := by
    have := b.rows j
    unfold heavy hi
    split <;> omega
  have v := all_meet H i
  simp_rw [e] at v
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,adj_wt] at v
  unfold hit load
  linarith only [v]

theorem meetsB (H : Candidate M) (b : BType (flipBoard M)) (i : Ix) :
    ((misses M i).card : ℤ) + 5*wt M i + hit M i -
        load M (light (flipBoard M)) i = 36 := by
  apply sum_meet_formula H _ i
  intro j
  have := b.rows j
  unfold heavy hi light lo
  split_ifs <;> omega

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


theorem fullA (H : Candidate M) (a : AType M) (b : AType (flipBoard M)) :
    complete M := by
  intro i hi
  have d := a.top i hi
  have e := a.rows i
  have v := meetsA H b i
  exact card_eq_zero.mp (by omega)

theorem equal_parts (G : Good M) (u : wt M i = 6) (v : wt M j = 6)
    (m : ∀ t ∈ near M j, 2 ≤ hit M t)
    (one : (near M i \ near M j).card ≤ 1) (sz : (near M i).card = (near M j).card) :
    near M i = near M j := by
  symm
  apply eq_of_subset_of_card_le _ sz.le
  intro t ht
  by_contra bad
  have u := part_bound G.valid (coverAt G u) (coverAt G v) ht bad
  have h := m _ ht
  rw [← labels_hit] at h
  omega

theorem force_three (G : Good M) (u : wt M i = 6) (v : wt M j = 6)
    (few : (near M i \ near M j).card ≤ 2) {t}
    (a : t ∈ near M j) (x : 3 ≤ hit M t) : t ∈ near M i := by
  by_contra bad
  have p := part_bound G.valid (coverAt G u) (coverAt G v) a bad
  rw [← labels_hit] at x
  omega
