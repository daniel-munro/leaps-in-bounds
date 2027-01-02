import LeapsInBounds.Proofs.Fringe.Partitions
import LeapsInBounds.Proofs.Fringe.Local

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


variable {M : Grid} {i j : Ix}

structure AType (M : Grid) : Prop where
  count : pop M = 15
  range : Within M fifteen

structure BType (M : Grid) : Prop where
  count : pop M = 16
  range : Within M sixteen

theorem AType.rows (a : AType M) (i : Ix) :
    (wt M i = 6 ∧ 1 ≤ hit M i ∧ hit M i ≤ 5) ∨
    (wt M i = 7 ∧ 1 ≤ hit M i ∧ hit M i ≤ 2) := by
  have v := a.range i
  simp only [fifteen,List.mem_cons,List.not_mem_nil,typ,Prod.mk.injEq] at v
  rcases v with p|p|p|p|p|p|p|p <;> first | contradiction | omega

theorem BType.rows (a : BType M) (i : Ix) :
    (wt M i = 5 ∧ hit M i = 4) ∨ (wt M i = 6 ∧ 3 ≤ hit M i ∧ hit M i ≤ 4) ∨
    (wt M i = 7 ∧ 2 ≤ hit M i ∧ hit M i ≤ 3) := by
  have v := a.range i
  simp only [sixteen,List.mem_cons,List.not_mem_nil,typ,Prod.mk.injEq] at v
  rcases v with p|p|p|p|p|p <;> first | contradiction | omega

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

def penalty (M : Grid) (i : Ix) := (hit M i-3)*(hit M i-4)

theorem penalty_bound (H : Candidate M) (r : regularTop (flipBoard M)) :
    ∑ i, penalty M i ≤ pop (flipBoard M) * (pop (flipBoard M) - 1) -
      42 * pop (flipBoard M) + 456 := by
  have e (i : Ix) : penalty M i =
      hit M i*(hit M i-1) - 6*hit M i + 12 := by unfold penalty; ring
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
        load M (light (flipBoard M)) i = 37 := by
  have a := all_meet H i
  simp_rw [q] at a
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,adj_wt] at a
  unfold hit load
  linarith only [a]

theorem meetsA (H : Candidate M) (b : AType (flipBoard M)) (i : Ix) :
    ((misses M i).card : ℤ) + 5*wt M i + hit M i = 37 := by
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
        load M (light (flipBoard M)) i = 37 := by
  apply sum_meet_formula H _ i
  intro j
  have := b.rows j
  unfold heavy hi light lo
  split_ifs <;> omega

def fee (M : Grid) (i : Ix) := penalty M i - 2 * heavy M i

theorem fee_bound (H : Candidate M) (a : AType M) (b : AType (flipBoard M)) :
    ∑ i, fee M i ≤ 6 := by
  have u := penalty_bound H b.top
  rw [b.count] at u
  unfold fee
  rw [sum_sub_distrib,← mul_sum]
  change ∑ i, penalty M i - 2 * pop M ≤ 6
  rw [a.count]
  omega

theorem fee_ok (a : AType M) (i : Ix) : 0 ≤ fee M i := by
  have v := a.range i
  simp only [fifteen,List.mem_cons,List.not_mem_nil,typ,Prod.mk.injEq] at v
  unfold fee penalty heavy hi
  rcases v with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|h <;>
    first | contradiction | (rw [p,q]; decide)

theorem fee_miss (H : Candidate M) (a : AType M) (b : AType (flipBoard M))
    (ht : i ∈ tall M) (e : misses M i ≠ ∅) : fee M i = 4 := by
  have v := (card_pos.mpr (nonempty_iff_ne_empty.mpr e))
  have w := a.top _ ht
  have u := meetsA H b i
  have t := a.rows i
  have x : hit M i = 1 := by omega
  unfold fee penalty heavy hi
  rw [w,x]
  decide

theorem atMostOne (H : Candidate M) (a : AType M) (b : AType (flipBoard M))
    (hi : i ∈ tall M) (hj : j ∈ tall M) (si : misses M i ≠ ∅)
    (sj : misses M j ≠ ∅) : i = j := by
  by_contra ne
  have u := (price_pair _ (fee_ok a) ne).trans (fee_bound H a b)
  rw [fee_miss H a b hi si,fee_miss H a b hj sj] at u
  omega

theorem fullA (H : Candidate M) (a : AType M) (b : AType (flipBoard M)) :
    complete M := by
  intro i ti
  by_contra bad
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr bad
  have ne := (miss_iff.mp hy).1
  have small : wt M y < 7 := by
    by_contra! e
    have m : misses M y ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,miss_comm.mp hy⟩
    exact ne (atMostOne H a b (tall_iff.mpr e) ti m bad)
  have force (j) (p : j ∈ labels M y) : misses (flipBoard M) j ≠ ∅ := by
    have z : j ∉ adj M i := fun r => disj_miss hy r (label_adj p)
    have q := miss_balance H z
    have pos := card_pos.mpr (show (misses M i ∩ adj (flipBoard M) j).Nonempty from
      ⟨y,mem_inter.mpr ⟨hy,flip_mem.mpr (label_adj p)⟩⟩)
    have w := a.top _ ti
    have t := b.top _ (label_high p)
    rw [← adj_wt] at w t
    intro eq
    rw [eq,empty_inter,card_empty] at q
    omega
  have u : (labels M y).card ≤ 1 := card_le_one.mpr fun j hj k hk =>
    atMostOne (reverse H) b a (label_high hj) (label_high hk) (force j hj) (force k hk)
  have w := labels_hit M y
  have r := a.rows y
  have g : hit M y = 1 := by omega
  have l : fee M y = 6 := by
    unfold fee penalty heavy hi
    rw [g,ite_eq_right (not_le.mpr small)]
    decide
  have p := (price_pair _ (fee_ok a) ne).trans (fee_bound H a b)
  rw [l,fee_miss H a b ti bad] at p
  omega
