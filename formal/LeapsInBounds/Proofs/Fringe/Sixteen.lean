import LeapsInBounds.Proofs.Fringe.Fifteen

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


open LeapsInBounds.Zarankiewicz

def offset (M : Grid) (i : Ix) := load M (light (flipBoard M)) i

def rebate (M : Grid) (i : Ix) := heavy M i * offset M i

def cost (M : Grid) (i : Ix) := penalty M i - 2 * heavy M i + 2 * rebate M i

structure CaseB (M : Grid) : Prop where
  valid : Candidate M
  left : BType M
  right : BType (flipBoard M)
  count : (ones M : ℤ) = 243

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

theorem rebate_sum : ∑ i, rebate M i = 4 := by
  have e (i : Ix) : light (flipBoard M) i * hit (flipBoard M) i = 4 * light (flipBoard M) i := by
    have := B.right.rows i
    unfold light lo
    split
    · rw [one_mul,mul_one]; omega
    · simp
  unfold rebate offset
  rw [transport]
  change ∑ j, light (flipBoard M) j * hit (flipBoard M) j = 4
  simp_rw [e]
  rw [← mul_sum,B.flip.light_sum,mul_one]

theorem misses_eq (i : Ix) :
    ((misses M i).card : ℤ) + 5*wt M i + hit M i - offset M i = 37 :=
  meetsB B.valid B.right i

theorem cost_total : ∑ i, cost M i ≤ 0 := by
  have a := penalty_bound B.valid B.right.top
  rw [B.right.count] at a
  unfold cost
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← pop,B.left.count,B.rebate_sum]
  omega

theorem pay_all (i : Ix) : 0 ≤ cost M i ∧
    (i ∈ tall M → cost M i = 2 * ((misses M i).card : ℤ)) := by
  have o := B.offset_range i
  have q := B.misses_eq i
  have v := B.left.range i
  simp only [sixteen,List.mem_cons,List.not_mem_nil,typ,Prod.mk.injEq] at v
  unfold cost penalty rebate heavy hi
  rw [tall_iff]
  rcases v with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|h <;>
    first | contradiction | rw [a,b]
  all_goals norm_num
  all_goals omega

theorem full : complete M := by
  intro i e
  have u := single_le_sum (f := cost M) (fun j _ => (B.pay_all j).1) (mem_univ i)
  rw [(B.pay_all i).2 e] at u
  have v := B.cost_total
  exact card_eq_zero.mp (by omega)

theorem good : Good M := ⟨B.valid,B.right.top,B.full,B.flip.full⟩

theorem lower (i : Ix) (u : wt M i < 7) : 3 ≤ hit M i ∧ hit M i ≤ 4 := by
  have := B.left.rows i
  omega

theorem misses_range (i j : Ix) (e : j ∈ misses M i) :
    3 ≤ hit M j ∧ hit M j ≤ 4 := B.lower j (missed_small B.full e)

theorem min_near (w : wt M i = 6) (j : Ix) (e : j ∈ near M i) : 3 ≤ hit M j :=
  (B.lower j (near_small B.full (by omega) e)).1

theorem weight_on_misses (i : Ix) :
    ∑ j ∈ misses M i, hit M j = (7 - wt M i)*(16 - hit M i) := by
  rw [missing_load B.good,B.right.count]

theorem min_sum (i : Ix) :
    ((misses M i).card : ℤ) * 3 ≤ (7-wt M i)*(16-hit M i) := by
  have e := sum_le_sum (s := misses M i) (f := fun _ => 3) (g := hit M)
    (fun j h => (B.misses_range i j h).1)
  rw [B.weight_on_misses,sum_const,nsmul_eq_mul] at e
  exact e

theorem zfacts (w : wt M i = 5) : hit M i = 4 ∧ offset M i = 0 ∧ (misses M i).card = 8 := by
  have := B.left.rows i
  have o := B.offset_range i
  have p := B.misses_eq i
  have v := B.min_sum i
  have x : hit M i = 4 := by omega
  rw [w,x] at v
  omega

theorem x3 (u : wt M i < 7) (x : hit M i = 3) :
    wt M i = 6 ∧ offset M i = 0 ∧ (misses M i).card = 4 := by
  have := B.left.rows i
  have o := B.offset_range i
  have p := B.misses_eq i
  have v := B.min_sum i
  have w : wt M i = 6 := by omega
  rw [w,x] at v
  omega

theorem rtype (u : wt M i < 7) (p : offset M i = 1) :
    wt M i = 6 ∧ hit M i = 4 ∧ (misses M i).card = 4 := by
  have a := B.left.rows i
  have v := B.misses_eq i
  have y := B.zfacts (i := i)
  have z := B.x3 u
  omega

end CaseB

/-- Ordinary rows through the exceptional column. -/
def through (M : Grid) (i : Ix) := offset M i - rebate M i
def Pivot (M : Grid) (i : Ix) : Prop := wt M i < 7 ∧ offset M i = 1

namespace CaseB
variable {M : Grid} {i j : Ix} (B : CaseB M)
include B

theorem through_sum : ∑ i, through M i = 1 := by
  unfold through
  rw [sum_sub_distrib,B.offset_sum,B.rebate_sum]
  decide

theorem through_nn (i : Ix) : 0 ≤ through M i := by
  have p := B.offset_range i
  unfold through rebate heavy hi
  split <;> simp; omega

theorem existsR : ∃ i, Pivot M i := by
  by_contra! no
  have e (i : Ix) (_ : i ∈ (univ : IdxSet)) : through M i = 0 := by
    have := no i
    unfold Pivot at this
    have v := B.offset_range i
    unfold through rebate heavy hi
    split <;> simp; omega
  have u := B.through_sum
  rw [sum_congr rfl e,sum_const_zero] at u
  contradiction

omit B in
theorem through_one (r : Pivot M i) : through M i = 1 := by
  unfold through rebate heavy hi
  rw [r.2,ite_eq_right (not_le.mpr r.1)]
  decide

theorem uniqR (a : Pivot M i) (b : Pivot M j) : i = j := by
  by_contra ne
  have t := price_pair (through M) B.through_nn ne
  rw [B.through_sum,through_one a,through_one b] at t
  omega
