import LeapsInBounds.Proofs.Rim.Profiles

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


open LeapsInBounds.Zarankiewicz

def zsum (M : Grid) := ∑ i, light M i * hit M i

def offset (M : Grid) (i : Ix) := load M (light (flipBoard M)) i

def rebate (M : Grid) (i : Ix) := heavy M i * offset M i

def cost (M : Grid) (i : Ix) := penalty M i - 2 * heavy M i + 2 * rebate M i - 2*(light M i * hit M i) + 6*light M i

structure CaseB (M : Grid) : Prop where
  valid : Candidate M
  left : BType M
  right : BType (flipBoard M)
  count : (ones M : ℤ) = 233

namespace CaseB
variable {M : Grid} {i j : Ix} (B : CaseB M)
include B

theorem flip : CaseB (flipBoard M) :=
  ⟨reverse B.valid,B.right,B.left,by rw [count_flip,B.count]⟩

theorem light_sum : ∑ i, light M i = 1 := by
  have e (i : Ix) : wt M i = 6 + heavy M i - light M i := by
    have := B.left.rows i
    unfold heavy hi light lo
    split_ifs <;> omega
  have u := weight_sum M
  simp_rw [e] at u
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,← pop,B.left.count,B.count] at u
  omega

theorem existsZ : ∃ i, wt M i = 5 := by
  by_contra! no
  have e (i : Ix) (_ : i ∈ (univ : IdxSet)) : light M i = 0 := by
    have := B.left.rows i
    have n := no i
    unfold light lo
    split <;> omega
  have u := B.light_sum
  rw [sum_congr rfl e,sum_const_zero] at u
  contradiction

theorem uniqZ (a : wt M i = 5) (b : wt M j = 5) : i = j := by
  by_contra ne
  have t := price_pair (light M) (lp M) ne
  rw [B.light_sum] at t
  unfold light lo at t
  rw [a,b] at t
  exact (by decide : ¬((if (5:ℤ) ≤ 5 then 1 else 0) + (if (5:ℤ) ≤ 5 then 1 else 0) ≤ (1:ℤ))) t

theorem offset_range (i : Ix) : 0 ≤ offset M i ∧ offset M i ≤ 1 := by
  unfold offset load
  refine ⟨sum_nonneg (fun j _ => lp _ j),?_⟩
  rw [← B.flip.light_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => lp _ j)

theorem offset_sum : ∑ i, offset M i = 5 := by
  have e (i : Ix) : wt (flipBoard M) i * light (flipBoard M) i = 5 * light (flipBoard M) i := by
    have := B.right.rows i
    unfold light lo
    split
    · congr 1; omega
    · simp
  unfold offset
  rw [load_sum]
  change ∑ j, wt (flipBoard M) j * light (flipBoard M) j = 5
  simp_rw [e]
  rw [← mul_sum,B.flip.light_sum,mul_one]

omit B in
theorem rebate_sum : ∑ i, rebate M i = zsum (flipBoard M) := by
  unfold rebate offset
  rw [transport]
  rfl


theorem misses_eq (i : Ix) :
    ((misses M i).card : ℤ) + 5*wt M i + hit M i - offset M i = 36 :=
  meetsB B.valid B.right i

theorem pay_all (i : Ix) : 0 ≤ cost M i ∧
    (i ∈ tall M → cost M i = 2 * ((misses M i).card : ℤ)) := by
  have o := B.offset_range i
  have q := B.misses_eq i
  have v := B.left.range i
  simp only [twelve,List.mem_cons,List.not_mem_nil,typ,Prod.mk.injEq] at v
  unfold cost penalty rebate heavy hi light lo
  rw [tall_iff]
  rcases v with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|h <;>
    first | contradiction | rw [a,b]
  all_goals norm_num
  all_goals omega

theorem cost_total : ∑ i, cost M i ≤ 2 * (zsum (flipBoard M) - zsum M) := by
  have a := penalty_bound B.valid B.right.top
  rw [B.right.count] at a
  unfold cost
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,
    ← mul_sum,← mul_sum,← mul_sum,← pop,← zsum,B.left.count,B.light_sum,rebate_sum]
  omega

theorem order : zsum M ≤ zsum (flipBoard M) := by
  have t := B.cost_total
  have h := sum_nonneg (s := univ) (f := cost M) (fun j _ => (B.pay_all j).1)
  omega

theorem balance : zsum (flipBoard M) = zsum M := le_antisymm B.flip.order B.order

theorem full : complete M := by
  intro i e
  have u := single_le_sum (f := cost M) (fun j _ => (B.pay_all j).1) (mem_univ i)
  rw [(B.pay_all i).2 e] at u
  have v := B.cost_total
  rw [B.balance] at v
  exact card_eq_zero.mp (by omega)

theorem good : Good M := ⟨B.valid,B.right.top,B.full,B.flip.full⟩

theorem z_load (w : wt M i = 5) : zsum M = hit M i := by
  have e (j : Ix) : light M j * hit M j = if j = i then hit M i else 0 := by
    by_cases d : j = i
    · subst j
      simp [light,lo,w]
    have h : wt M j ≠ 5 := fun t => d (B.uniqZ t w)
    have a := B.left.rows j
    have u : ¬ wt M j ≤ 5 := by omega
    simp [light,lo,d,u]
  unfold zsum
  simp_rw [e]
  simp

theorem zone : zsum M = 3 ∨ zsum M = 4 := by
  obtain ⟨i,w⟩ := B.existsZ
  have h := B.left.rows i
  rw [B.z_load w]
  omega

theorem min_near (w : wt M i = 6) (j : Ix) (e : j ∈ near M i) : 2 ≤ hit M j := by
  have d := near_small B.full (by omega) e
  have l := B.left.rows j
  omega

theorem weight_on_misses (i : Ix) :
    ∑ j ∈ misses M i, hit M j = (7 - wt M i)*(12 - hit M i) := by
  rw [missing_load B.good,B.right.count]

theorem tall_hit (h : i ∈ tall M) : hit M i = 1 + offset M i := by
  have a := B.misses_eq i
  rw [B.full _ h,card_empty,B.left.top _ h] at a
  omega

theorem count_heavy (u : wt M i < 7) : ∑ j ∈ adj M i, hit (flipBoard M) j = 12 := by
  have eq : tall M ∩ misses M i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨h,m⟩ := mem_inter.mp hj
    exact not_lt.mpr (tall_iff.mp h) (missed_small B.full m)
  have a := num_meet B.valid i (tall M) (fun h => not_lt.mpr (tall_iff.mp h) u)
  rw [eq,card_empty,add_zero,count_cross] at a
  have v := congrArg (fun n : ℕ => (n : ℤ)) a
  rw [Nat.cast_sum,tall_pop,B.left.count] at v
  simp_rw [← labels_hit]
  exact v

theorem z_bound (w : wt M i = 5) : hit M i ≤ 3 + offset M i := by
  have e (j : Ix) (_ : j ∈ adj M i) :
      hit (flipBoard M) j + heavy (flipBoard M) j ≤ 3 + light (flipBoard M) j := by
    have v := B.right.rows j
    unfold light lo heavy hi
    split_ifs <;> omega
  have a := sum_le_sum e
  rw [sum_add_distrib,sum_add_distrib,B.count_heavy (by omega),sum_const,
    nsmul_eq_mul,adj_wt,w] at a
  change 12 + hit M i ≤ 5*3 + offset M i at a
  omega

theorem zmiss_six (w : wt M i = 5) (e : j ∈ misses M i) : wt M j = 6 := by
  have u := missed_small B.full e
  have v := B.left.rows j
  have l : wt M j ≠ 5 := fun d => (miss_iff.mp e).1 (B.uniqZ d w)
  omega
